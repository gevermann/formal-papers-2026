/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suvradip Chakraborty, James Hulett,
   Dakshita Khurana, and Kabir Tomer, "Non-Trivial Zero-Knowledge Implies One-Way Functions",
   arXiv:2602.17651v1, 2026. Original paper copyright (c) 2026 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties.
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_17651.Prelims
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Way Functions from Non-Trivial NIZK (Section 3)

Formalizes Section 3 of Chakraborty, Hulett, Khurana, and Tomer (`arXiv:2602.17651v1`):
- `NIZKProtocol`: genuine `(ε_c, ε_s, ε_zk)`-NIZK protocol `(Gen, Pro, Ver, Sim)`
- `nizkDecider` (Algorithm 1) and `nizkDistinguisher` (Algorithm 2)
- `clm_bad_crs`: Claim 1 — bounding `Pr[crs is bad | crs ← Gen(1^n)] ≤ ε_zk + ε_c + 1/(4p(n))`
- `nizk_decider_gap`: decider acceptance gap between `x ∈ L` and `x ∉ L`
- `thm_nizk_to_owf_wc`: Theorem 7 — non-trivial NIZK for `L ∉ ioP/poly` implies `aiOWF`
- `cor_nizk_to_owf`: Corollary 3 — non-trivial NIZK for all `NP` implies standard `OWF`
  (provided `NP ⊈ ioP/poly`).
-/

public section

namespace Papers.arxiv_2602_17651

open scoped BigOperators

/-! ### Genuine NIZK Protocol Definition (Section 2.4) -/

/-- An `(ε_c, ε_s, ε_zk)`-NIZK protocol `(Gen, Pro, Ver)` with simulator `Sim` for language `L`
in computational model `M`. -/
structure NIZKProtocol (M : CompModel) (L : Lang) (εc εs εzk : ℕ → ℝ) where
  /-- CRS length `crsLen(n)`. -/
  crsLen : ℕ → ℕ
  /-- Proof length `prfLen(n)`. -/
  prfLen : ℕ → ℕ
  /-- Simulator randomness length `simRandLen(n)`. -/
  simRandLen : ℕ → ℕ
  hcrsLen : PolyBounded (fun n ↦ (crsLen n : ℝ))
  hprfLen : PolyBounded (fun n ↦ (prfLen n : ℝ))
  hsimRandLen : PolyBounded (fun n ↦ (simRandLen n : ℝ))
  /-- CRS generator `Gen(1^n)`. -/
  gen : ∀ n, FinDist (BitString (crsLen n))
  /-- `Gen` is uniformly PPT. -/
  gen_uniform : M.IsUniformPPT (fun n (_ : BitString n) ↦ gen n)
  /-- Honest prover `Pro(crs, x)`. -/
  pro : ∀ n, BitString (crsLen n) → BitString n → FinDist (BitString (prfLen n))
  /-- Deterministic verifier `Ver(crs, x, π)`. -/
  ver : ∀ n, BitString (crsLen n) → BitString n → BitString (prfLen n) → Bool
  /-- Deterministic simulator `Sim(x; r)`. -/
  sim : ∀ n, BitString n → BitString (simRandLen n) → BitString (crsLen n) × BitString (prfLen n)
  ver_det : M.IsUniformDet
    (fun n (q : BitString (crsLen n) × BitString n × BitString (prfLen n)) ↦
      ver n q.1 q.2.1 q.2.2)
  sim_det : M.IsUniformDet
    (fun n (q : BitString n × BitString (simRandLen n)) ↦ sim n q.1 q.2)
  /-- Completeness: `Pr[Ver(crs, x, π) = 1] ≥ 1 - ε_c(n)` for `x ∈ L`. -/
  completeness : ∀ n (x : BitString n), L n x = true →
    1 - εc n ≤ eventProb ((gen n).bind fun crs ↦
      (pro n crs x).bind fun prf ↦ FinDist.pure (ver n crs x prf)) id
  /-- Non-adaptive computational soundness: for any non-uniform PPT `P̃`,
  `Pr[Ver(crs, x, π̃) = 1] ≤ ε_s(n)` for `x ∉ L` and large `n`. -/
  soundness :
    ∀ Ptilde : ∀ n, BitString n × BitString (crsLen n) → FinDist (BitString (prfLen n)),
      M.IsNonUniformPPT Ptilde →
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ x : BitString n, L n x = false →
        eventProb ((gen n).bind fun crs ↦
          (Ptilde n (x, crs)).bind fun prf ↦ FinDist.pure (ver n crs x prf)) id ≤ εs n
  /-- Zero-knowledge: for any non-uniform PPT distinguisher `D`,
  `|Pr[D(x, Sim(x)) = 1] - Pr[D(x, crs, π) = 1]| ≤ ε_zk(n)` for `x ∈ L` and large `n`. -/
  zeroKnowledge :
    ∀ D : ∀ n, BitString n × BitString (crsLen n) × BitString (prfLen n) → FinDist Bool,
      M.IsNonUniformPPT D →
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ x : BitString n, L n x = true →
        |eventProb ((FinDist.uniform (BitString (simRandLen n))).bind fun r ↦
            let cp := sim n x r
            D n (x, cp.1, cp.2)) id -
          eventProb ((gen n).bind fun crs ↦
            (pro n crs x).bind fun prf ↦ D n (x, crs, prf)) id| ≤ εzk n

/-! ### Algorithms 1 & 2 and Claim 1 (`clm:bad-crs`) -/

/-- Auxiliary-input sampler `M(x; r) := (Sim(x; r)).1` outputting the CRS component. -/
@[expose] def nizkCRSSampler {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : NIZKProtocol M L εc εs εzk) : Sampler M where
  mIn := P.simRandLen
  mOut := P.crsLen
  hmIn := P.hsimRandLen
  hmOut := P.hcrsLen
  eval n x r := (P.sim n x r).1
  isUniform := M.det_comp P.sim_det M.det_fst

/-- Single-iteration acceptance distribution of `N(x, crs)` followed by
`Ver(crs, x, Sim(x; r').2)`. -/
noncomputable def nizkSingleIter {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : NIZKProtocol M L εc εs εzk)
    (N : ∀ n, BitString n → BitString (P.crsLen n) → FinDist (BitString (P.simRandLen n)))
    (n : ℕ) (x : BitString n) (crs : BitString (P.crsLen n)) : FinDist Bool :=
  (N n x crs).bind fun r' ↦ FinDist.pure (P.ver n crs x (P.sim n x r').2)

/-- Acceptance probability `p_crs` of a single iteration in Algorithm 1 / Algorithm 2. -/
noncomputable def nizkPCrs {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : NIZKProtocol M L εc εs εzk)
    (N : ∀ n, BitString n → BitString (P.crsLen n) → FinDist (BitString (P.simRandLen n)))
    (n : ℕ) (x : BitString n) (crs : BitString (P.crsLen n)) : ℝ :=
  (nizkSingleIter P N n x crs).prob true

/-- Algorithm 2 (`alg:nizk-distinguisher`): Distinguisher `D(x, (crs, π))` running `T(n)`
iterations and accepting iff `count ≤ 1.5 * n` and `Ver(crs, x, π) = 1`. -/
noncomputable def nizkDistinguisher {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : NIZKProtocol M L εc εs εzk)
    (N : ∀ n, BitString n → BitString (P.crsLen n) → FinDist (BitString (P.simRandLen n)))
    (T : ℕ → ℕ)
    (n : ℕ) (q : BitString n × BitString (P.crsLen n) × BitString (P.prfLen n)) :
    FinDist Bool :=
  (FinDist.iid (T n) (nizkSingleIter P N n q.1 q.2.1)).bind fun v ↦
    FinDist.pure (decide (2 * countTrue v ≤ 3 * n) &&
      P.ver n q.2.1 q.1 q.2.2)

/-- Algorithm 1 (`alg:nizk-decider`): Decider `Alg(x)` sampling `crs ← Gen(1^n)`, running `T(n)`
iterations of `N(x, crs)` + `Sim` + `Ver`, and accepting iff at least one iteration accepts. -/
noncomputable def nizkDecider {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : NIZKProtocol M L εc εs εzk)
    (N : ∀ n, BitString n → BitString (P.crsLen n) → FinDist (BitString (P.simRandLen n)))
    (T : ℕ → ℕ)
    (n : ℕ) (x : BitString n) : FinDist Bool :=
  (P.gen n).bind fun crs ↦
    (FinDist.iid (T n) (nizkSingleIter P N n x crs)).bind fun v ↦
      FinDist.pure (decide (1 ≤ countTrue v))

/-- Malicious prover `P̃(x, crs)` extracted from `nizkDecider` for the soundness argument:
samples `T(n)` candidate proofs via `N(x, crs)` + `Sim` and outputs the first accepting proof. -/
noncomputable def nizkSoundnessAdv {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : NIZKProtocol M L εc εs εzk)
    (N : ∀ n, BitString n → BitString (P.crsLen n) → FinDist (BitString (P.simRandLen n)))
    (T : ℕ → ℕ)
    (n : ℕ) (q : BitString n × BitString (P.crsLen n)) :
    FinDist (BitString (P.prfLen n)) :=
  (FinDist.iid (T n) ((N n q.1 q.2).bind fun r' ↦ FinDist.pure (P.sim n q.1 r').2)).bind
    fun v ↦ FinDist.pure (if h : 0 < T n then
      (List.ofFn v).find? (P.ver n q.2 q.1) |>.getD (v ⟨0, h⟩) else fun _ ↦ false)

private lemma finDist_bool_eq_bernoulli (μ : FinDist Bool) :
    μ = FinDist.bernoulli (μ.prob true) (μ.nonneg true) (by
      have hsum : μ.prob true + μ.prob false = 1 := by
        simpa [Fintype.sum_bool] using μ.sum_eq_one
      linarith [μ.nonneg false]) := by
  cases μ with
  | mk prob nonneg sum_eq_one =>
    simp only [FinDist.bernoulli, FinDist.mk.injEq]
    funext b
    cases b with
    | true => rfl
    | false =>
      have hsum : prob true + prob false = 1 := by simpa [Fintype.sum_bool] using sum_eq_one
      simp; linarith

private lemma eventProb_pure_id (b : Bool) :
    eventProb (FinDist.pure b) id = if b then 1 else 0 := by
  simp [eventProb, FinDist.pure]

private lemma eventProb_bernoulli_none (m : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    eventProb (FinDist.iid m (FinDist.bernoulli q hq0 hq1))
        (fun v ↦ decide (1 ≤ countTrue v)) =
      1 - (1 - q) ^ m := by
  have hcompl :
      eventProb (FinDist.iid m (FinDist.bernoulli q hq0 hq1))
          (fun v ↦ !(decide (1 ≤ countTrue v))) =
        (1 - q) ^ m := by
    have heq : ∀ v : Fin m → Bool, (!(decide (1 ≤ countTrue v))) = decide (v = fun _ ↦ false) := by
      intro v
      by_cases hv : v = fun _ ↦ false
      · subst hv; simp [countTrue]
      · have hne : ∃ i, v i = true := by
          by_contra hno
          apply hv
          funext i
          cases hvi : v i <;> simp_all
        obtain ⟨i, hi⟩ := hne
        have hpos : 0 < countTrue v := by
          rw [countTrue, Finset.card_pos]
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
        have h1 : 1 ≤ countTrue v := Nat.succ_le_of_lt hpos
        simp [hv, h1]
    simp only [eventProb]
    have hsum :
        ∑ v : Fin m → Bool,
          (if (!(decide (1 ≤ countTrue v))) = true then
            (FinDist.iid m (FinDist.bernoulli q hq0 hq1)).prob v else 0) =
          (FinDist.iid m (FinDist.bernoulli q hq0 hq1)).prob (fun _ ↦ false) := by
      rw [Finset.sum_eq_single (fun _ ↦ false)]
      · simp [countTrue]
      · intro v _ hne
        rw [heq v]
        simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hsum]
    simp only [FinDist.iid, FinDist.bernoulli, ↓reduceIte, Bool.false_eq_true,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hc := eventProb_compl (FinDist.iid m (FinDist.bernoulli q hq0 hq1))
    (fun v ↦ decide (1 ≤ countTrue v))
  linarith

private lemma nizkSingleIter_prob_le_one {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : NIZKProtocol M L εc εs εzk)
    (N : ∀ n, BitString n → BitString (P.crsLen n) → FinDist (BitString (P.simRandLen n)))
    (n : ℕ) (x : BitString n) (crs : BitString (P.crsLen n)) :
    nizkPCrs P N n x crs ≤ 1 := by
  have hsum : (nizkSingleIter P N n x crs).prob true +
      (nizkSingleIter P N n x crs).prob false = 1 := by
    simpa [Fintype.sum_bool] using (nizkSingleIter P N n x crs).sum_eq_one
  unfold nizkPCrs
  linarith [(nizkSingleIter P N n x crs).nonneg false]

private lemma nizkSingleIter_eq_bernoulli {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : NIZKProtocol M L εc εs εzk)
    (N : ∀ n, BitString n → BitString (P.crsLen n) → FinDist (BitString (P.simRandLen n)))
    (n : ℕ) (x : BitString n) (crs : BitString (P.crsLen n)) :
    nizkSingleIter P N n x crs =
      FinDist.bernoulli (nizkPCrs P N n x crs) ((nizkSingleIter P N n x crs).nonneg true)
        (nizkSingleIter_prob_le_one P N n x crs) :=
  finDist_bool_eq_bernoulli (nizkSingleIter P N n x crs)

/-- `nizkDistinguisher` is non-uniform PPT whenever `N` is non-uniform PPT and `T` is
polynomially bounded. -/
lemma nizkDistinguisher_isNonUniformPPT {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : NIZKProtocol M L εc εs εzk)
    (N : ∀ n, BitString n → BitString (P.crsLen n) → FinDist (BitString (P.simRandLen n)))
    (hN : M.IsNonUniformPPT (fun n (q : BitString n × BitString (P.crsLen n)) ↦ N n q.1 q.2))
    (T : ℕ → ℕ) (hT : PolyBounded (fun n ↦ (T n : ℝ))) :
    M.IsNonUniformPPT (nizkDistinguisher P N T) := by
  unfold nizkDistinguisher
  have hproj : M.IsUniformDet
      (fun n (q : BitString n × BitString (P.crsLen n) × BitString (P.prfLen n)) ↦
        (q.1, q.2.1)) :=
    M.det_pair M.det_fst (M.det_comp M.det_snd M.det_fst)
  have hN' : M.IsNonUniformPPT
      (fun n (q : BitString n × BitString (P.crsLen n) × BitString (P.prfLen n)) ↦
        N n q.1 q.2.1) :=
    M.nonuniform_precomp hproj hN
  have hsim_arg : M.IsUniformDet
      (fun n (p : (BitString n × BitString (P.crsLen n) × BitString (P.prfLen n)) ×
        BitString (P.simRandLen n)) ↦ P.sim n p.1.1 p.2) :=
    M.det_comp (M.det_pair (M.det_comp M.det_fst M.det_fst) M.det_snd) P.sim_det
  have hgetCrs : M.IsUniformDet
      (fun n (p : (BitString n × BitString (P.crsLen n) × BitString (P.prfLen n)) ×
        BitString (P.simRandLen n)) ↦ p.1.2.1) :=
    M.det_comp (M.det_comp M.det_fst M.det_snd) M.det_fst
  have harg : M.IsUniformDet
      (fun n (p : (BitString n × BitString (P.crsLen n) × BitString (P.prfLen n)) ×
        BitString (P.simRandLen n)) ↦
        (p.1.2.1, p.1.1, (P.sim n p.1.1 p.2).2)) :=
    M.det_pair hgetCrs
      (M.det_pair (M.det_comp M.det_fst M.det_fst) (M.det_comp hsim_arg M.det_snd))
  have hver_det : M.IsUniformDet
      (fun n (p : (BitString n × BitString (P.crsLen n) × BitString (P.prfLen n)) ×
        BitString (P.simRandLen n)) ↦ P.ver n p.1.2.1 p.1.1 (P.sim n p.1.1 p.2).2) :=
    M.det_comp harg P.ver_det
  have hstep : M.IsNonUniformPPT (fun n (q : BitString n × BitString (P.crsLen n) ×
      BitString (P.prfLen n)) ↦ nizkSingleIter P N n q.1 q.2.1) :=
    M.nonuniform_bind hN' (M.uniform_to_nonuniform (M.det_to_uniform hver_det))
  have hswap : M.IsUniformDet
      (fun n (q : BitString n × BitString (P.crsLen n) × BitString (P.prfLen n)) ↦
        (q.2.1, q.1, q.2.2)) :=
    M.det_pair (M.det_comp M.det_snd M.det_fst)
      (M.det_pair M.det_fst (M.det_comp M.det_snd M.det_snd))
  have hverWrap : M.IsUniformDet
      (fun n (q : BitString n × BitString (P.crsLen n) × BitString (P.prfLen n)) ↦
        P.ver n q.2.1 q.1 q.2.2) :=
    M.det_comp hswap P.ver_det
  exact M.nonuniform_repeat T hT _ _
    hstep (M.det_count_and T
      (fun n (q : BitString n × BitString (P.crsLen n) × BitString (P.prfLen n)) ↦
        P.ver n q.2.1 q.1 q.2.2)
      hT hverWrap)

/-- `nizkDecider` is non-uniform PPT whenever `N` is non-uniform PPT and `T` is
polynomially bounded. -/
lemma nizkDecider_isNonUniformPPT {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : NIZKProtocol M L εc εs εzk)
    (N : ∀ n, BitString n → BitString (P.crsLen n) → FinDist (BitString (P.simRandLen n)))
    (hN : M.IsNonUniformPPT (fun n (q : BitString n × BitString (P.crsLen n)) ↦ N n q.1 q.2))
    (T : ℕ → ℕ) (hT : PolyBounded (fun n ↦ (T n : ℝ))) :
    M.IsNonUniformPPT (nizkDecider P N T) := by
  have hver_det : M.IsUniformDet
      (fun n (p : (BitString n × BitString (P.crsLen n)) × BitString (P.simRandLen n)) ↦
        P.ver n p.1.2 p.1.1 (P.sim n p.1.1 p.2).2) := by
    have hsim_arg : M.IsUniformDet
        (fun n (p : (BitString n × BitString (P.crsLen n)) × BitString (P.simRandLen n)) ↦
          P.sim n p.1.1 p.2) :=
      M.det_comp (M.det_pair (M.det_comp M.det_fst M.det_fst) M.det_snd) P.sim_det
    have harg : M.IsUniformDet
        (fun n (p : (BitString n × BitString (P.crsLen n)) × BitString (P.simRandLen n)) ↦
          (p.1.2, p.1.1, (P.sim n p.1.1 p.2).2)) :=
      M.det_pair (M.det_comp M.det_fst M.det_snd)
        (M.det_pair (M.det_comp M.det_fst M.det_fst) (M.det_comp hsim_arg M.det_snd))
    exact M.det_comp harg P.ver_det
  have hstep : M.IsNonUniformPPT (fun n (q : BitString n × BitString (P.crsLen n)) ↦
      nizkSingleIter P N n q.1 q.2) :=
    M.nonuniform_bind hN (M.uniform_to_nonuniform (M.det_to_uniform hver_det))
  have hinner : M.IsNonUniformPPT
      (fun n (q : BitString n × BitString (P.crsLen n)) ↦
        (FinDist.iid (T n) (nizkSingleIter P N n q.1 q.2)).bind fun v ↦
          FinDist.pure (decide (1 ≤ countTrue v))) :=
    M.nonuniform_repeat T hT (fun n (q : BitString n × BitString (P.crsLen n)) ↦
        nizkSingleIter P N n q.1 q.2)
      (fun _ _ v ↦ decide (1 ≤ countTrue v)) hstep (M.det_count_any T hT)
  exact M.nonuniform_bind (M.uniform_to_nonuniform P.gen_uniform) hinner

/-- `nizkSoundnessAdv` is non-uniform PPT whenever `N` is non-uniform PPT and `T` is
polynomially bounded. -/
lemma nizkSoundnessAdv_isNonUniformPPT {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : NIZKProtocol M L εc εs εzk)
    (N : ∀ n, BitString n → BitString (P.crsLen n) → FinDist (BitString (P.simRandLen n)))
    (hN : M.IsNonUniformPPT (fun n (q : BitString n × BitString (P.crsLen n)) ↦ N n q.1 q.2))
    (T : ℕ → ℕ) (hT : PolyBounded (fun n ↦ (T n : ℝ))) :
    M.IsNonUniformPPT (nizkSoundnessAdv P N T) := by
  have hsim_det : M.IsUniformDet
      (fun n (p : (BitString n × BitString (P.crsLen n)) × BitString (P.simRandLen n)) ↦
        (P.sim n p.1.1 p.2).2) :=
    M.det_comp (M.det_comp (M.det_pair (M.det_comp M.det_fst M.det_fst) M.det_snd) P.sim_det)
      M.det_snd
  have hstep : M.IsNonUniformPPT (fun n (q : BitString n × BitString (P.crsLen n)) ↦
      (N n q.1 q.2).bind fun r' ↦ FinDist.pure (P.sim n q.1 r').2) :=
    M.nonuniform_bind hN (M.uniform_to_nonuniform (M.det_to_uniform hsim_det))
  have hver_det : M.IsUniformDet
      (fun n (p : (BitString n × BitString (P.crsLen n)) × BitString (P.prfLen n)) ↦
        P.ver n p.1.2 p.1.1 p.2) :=
    M.det_comp (M.det_pair (M.det_comp M.det_fst M.det_snd)
      (M.det_pair (M.det_comp M.det_fst M.det_fst) M.det_snd)) P.ver_det
  have hfind := M.det_first_accept T (fun n (q : BitString n × BitString (P.crsLen n)) prf ↦
    P.ver n q.2 q.1 prf) (fun _ _ ↦ false) hT hver_det
  exact M.nonuniform_repeat T hT _ _ hstep hfind

/-- **Claim 1** (`clm:bad-crs`): For `x ∈ L ∩ {0,1}^n` at an `io-UE` index `n` with
`T(n) = 20 * n * pNat(n)` sufficiently large,
`Pr[p_crs ≤ 1 / (20 * pNat n) | crs ← Gen(1^n)] ≤ ε_zk(n) + ε_c(n) + 1 / (4 * pNat n)`. -/
theorem clm_bad_crs {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : NIZKProtocol M L εc εs εzk)
    (N : ∀ n, BitString n → BitString (P.crsLen n) → FinDist (BitString (P.simRandLen n)))
    (pNat : ℕ → ℕ) (hpNat_pos : ∀ n, 1 ≤ pNat n)
    (n : ℕ) (hn1 : 1 ≤ n)
    (hexp_16 : Real.exp (-((n : ℝ) / 16)) ≤ 1 / (20 * (pNat n : ℝ)))
    (hexp_24 : Real.exp (-((n : ℝ) / 24)) ≤ 1 / (20 * (pNat n : ℝ)))
    (x : BitString n) (hx : L n x = true)
    (hioue : statDist (samplerRealPair (nizkCRSSampler P) n x)
      (samplerExtrapPair (nizkCRSSampler P) N n x) ≤ 1 / (20 * (pNat n : ℝ)))
    (hzk : |eventProb ((FinDist.uniform (BitString (P.simRandLen n))).bind fun r ↦
        let cp := P.sim n x r
        nizkDistinguisher P N (fun k ↦ 20 * k * pNat k) n (x, cp.1, cp.2)) id -
      eventProb ((P.gen n).bind fun crs ↦
        (P.pro n crs x).bind fun prf ↦
          nizkDistinguisher P N (fun k ↦ 20 * k * pNat k) n (x, crs, prf)) id| ≤ εzk n) :
    eventProb (P.gen n) (fun crs ↦ decide (nizkPCrs P N n x crs ≤ 1 / (20 * (pNat n : ℝ)))) ≤
      εzk n + εc n + 1 / (4 * (pNat n : ℝ)) := by
  let T : ℕ → ℕ := fun k ↦ 20 * k * pNat k
  let D := nizkDistinguisher P N T
  let pR : ℝ := (pNat n : ℝ)
  have hp_pos : 0 < pR := Nat.cast_pos.mpr (hpNat_pos n)
  have hp0 : pR ≠ 0 := hp_pos.ne'
  -- Step 1: Bound `simAccept` using `io-UE` + `statDist_bind_le` + Chernoff lower tail
  let postSim : BitString (P.simRandLen n) × BitString (P.crsLen n) → FinDist Bool :=
    fun p ↦ D n (x, p.2, (P.sim n x p.1).2)
  have hreal_eq :
      ((FinDist.uniform (BitString (P.simRandLen n))).bind fun r ↦
        let cp := P.sim n x r
        D n (x, cp.1, cp.2)) =
      (samplerRealPair (nizkCRSSampler P) n x).bind postSim := by
    dsimp only [samplerRealPair, nizkCRSSampler]
    symm
    erw [FinDist.bind_assoc]
    refine congrArg ((FinDist.uniform (BitString (P.simRandLen n))).bind) (funext fun r ↦ ?_)
    exact FinDist.pure_bind (r, (P.sim n x r).1) postSim
  have hextrap_eq :
      ((FinDist.uniform (BitString (P.simRandLen n))).bind fun r ↦
        let crs := (P.sim n x r).1
        (N n x crs).bind fun r' ↦ D n (x, crs, (P.sim n x r').2)) =
      (samplerExtrapPair (nizkCRSSampler P) N n x).bind postSim := by
    dsimp only [samplerExtrapPair, nizkCRSSampler]
    symm
    erw [FinDist.bind_assoc]
    refine congrArg ((FinDist.uniform (BitString (P.simRandLen n))).bind) (funext fun r ↦ ?_)
    erw [FinDist.bind_assoc]
    refine congrArg ((N n x (P.sim n x r).1).bind) (funext fun r' ↦ ?_)
    exact FinDist.pure_bind (r', (P.sim n x r).1) postSim
  have hstat_diff :
      |eventProb ((FinDist.uniform (BitString (P.simRandLen n))).bind fun r ↦
          let cp := P.sim n x r
          D n (x, cp.1, cp.2)) id -
        eventProb ((FinDist.uniform (BitString (P.simRandLen n))).bind fun r ↦
          let crs := (P.sim n x r).1
          (N n x crs).bind fun r' ↦ D n (x, crs, (P.sim n x r').2)) id| ≤
      1 / (20 * pR) := by
    rw [hreal_eq, hextrap_eq]
    exact le_trans (abs_eventProb_sub_le_statDist _ _ id)
      (le_trans (statDist_bind_le _ _ postSim) hioue)
  have hper_crs_extrap : ∀ crs : BitString (P.crsLen n),
      eventProb ((N n x crs).bind fun r' ↦ D n (x, crs, (P.sim n x r').2)) id ≤
        1 / (20 * pR) + 1 / (10 * pR) := by
    intro crs
    let q := nizkPCrs P N n x crs
    have hq0 : 0 ≤ q := (nizkSingleIter P N n x crs).nonneg true
    have hq1 : q ≤ 1 := nizkSingleIter_prob_le_one P N n x crs
    have heq_prod :
        eventProb ((N n x crs).bind fun r' ↦ D n (x, crs, (P.sim n x r').2)) id =
          q * eventProb (FinDist.iid (T n) (nizkSingleIter P N n x crs))
            (fun v ↦ decide ((countTrue v : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ))) := by
      rw [eventProb_bind]
      have hrewrite :
          ∑ r' : BitString (P.simRandLen n), (N n x crs).prob r' *
              eventProb (D n (x, crs, (P.sim n x r').2)) id =
            (∑ r' : BitString (P.simRandLen n), (N n x crs).prob r' *
                (if P.ver n crs x (P.sim n x r').2 then 1 else 0)) *
              eventProb (FinDist.iid (T n) (nizkSingleIter P N n x crs))
                (fun v ↦ decide ((countTrue v : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r' _ ↦ ?_
        simp only [D, nizkDistinguisher, eventProb_bind, eventProb_pure_id]
        have heq_dec : (fun v : Fin (T n) → Bool ↦ decide (2 * countTrue v ≤ 3 * n)) =
            (fun v ↦ decide ((countTrue v : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ))) := by
          funext v
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]
          constructor
          · intro h
            have h' : (2 : ℝ) * (countTrue v : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast h
            linarith
          · intro h
            have h' : (2 : ℝ) * (countTrue v : ℝ) ≤ 3 * (n : ℝ) := by linarith
            exact_mod_cast h'
        have hsum_eq :
            (∑ v : Fin (T n) → Bool,
                (FinDist.iid (T n) (nizkSingleIter P N n x crs)).prob v *
                  (if decide (2 * countTrue v ≤ 3 * n) = true then (1 : ℝ) else 0)) =
              eventProb (FinDist.iid (T n) (nizkSingleIter P N n x crs))
                (fun v ↦ decide ((countTrue v : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ))) := by
          simp only [eventProb]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          have hd : decide (2 * countTrue v ≤ 3 * n) =
              decide ((countTrue v : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ)) := congrFun heq_dec v
          rw [hd]
          by_cases h : decide ((countTrue v : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ)) = true <;> simp [h]
        by_cases hv : P.ver n crs x (P.sim n x r').2 = true
        · simp only [hv, Bool.and_true, ↓reduceIte, hsum_eq]; ring
        · simp [hv]
      rw [hrewrite]
      congr 1
      simp only [q, nizkPCrs, nizkSingleIter, FinDist.bind, FinDist.pure]
      refine Finset.sum_congr rfl fun r' _ ↦ ?_
      by_cases hv : P.ver n crs x (P.sim n x r').2 = true <;> simp [hv]
    rw [heq_prod]
    by_cases hgood : 1 / (10 * pR) ≤ q
    · have hthresh : (3 / 2 : ℝ) * (n : ℝ) ≤ (3 / 4 : ℝ) * (T n : ℝ) * q := by
        have hT_eq : (T n : ℝ) = 20 * (n : ℝ) * pR := by dsimp only [T, pR]; push_cast; ring
        rw [hT_eq]
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have hmul :
            (3 / 4 : ℝ) * (20 * (n : ℝ) * pR) * (1 / (10 * pR)) = (3 / 2 : ℝ) * (n : ℝ) := by
          field_simp [hp0]; ring
        nlinarith [mul_le_mul_of_nonneg_left hgood
          (show 0 ≤ (3 / 4 : ℝ) * (20 * (n : ℝ) * pR) by positivity)]
      have hmono :
          eventProb (FinDist.iid (T n) (nizkSingleIter P N n x crs))
              (fun v ↦ decide ((countTrue v : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ))) ≤
            eventProb (FinDist.iid (T n) (FinDist.bernoulli q hq0 hq1))
              (fun v ↦ decide ((countTrue v : ℝ) ≤ (3 / 4 : ℝ) * (T n : ℝ) * q)) := by
        rw [← nizkSingleIter_eq_bernoulli P N n x crs]
        exact eventProb_mono _ _ _ fun v hv ↦ by
          simp only [decide_eq_true_eq] at hv ⊢
          linarith
      have hchern := chernoff_mult_below_quarter (T n) hq0 hq1
      have hexp_le : Real.exp (-((T n : ℝ) * q / 32)) ≤ Real.exp (-((n : ℝ) / 16)) := by
        rw [Real.exp_le_exp]
        have hT_eq : (T n : ℝ) = 20 * (n : ℝ) * pR := by dsimp only [T, pR]; push_cast; ring
        rw [hT_eq]
        have h2n : 2 * (n : ℝ) ≤ 20 * (n : ℝ) * pR * q := by
          have h1 : 20 * (n : ℝ) * pR * (1 / (10 * pR)) = 2 * (n : ℝ) := by
            field_simp [hp0]; ring
          nlinarith [mul_le_mul_of_nonneg_left hgood (show 0 ≤ 20 * (n : ℝ) * pR by positivity)]
        linarith
      have hprob_le :
          eventProb (FinDist.iid (T n) (nizkSingleIter P N n x crs))
              (fun v ↦ decide ((countTrue v : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ))) ≤
            1 / (20 * pR) :=
        le_trans hmono (le_trans hchern (le_trans hexp_le hexp_16))
      calc q * eventProb (FinDist.iid (T n) (nizkSingleIter P N n x crs))
              (fun v ↦ decide ((countTrue v : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ)))
          ≤ 1 * (1 / (20 * pR)) := mul_le_mul hq1 hprob_le (eventProb_nonneg _ _) (by norm_num)
        _ ≤ 1 / (20 * pR) + 1 / (10 * pR) := by linarith [show 0 ≤ 1 / (10 * pR) by positivity]
    · push Not at hgood
      have hle1 : eventProb (FinDist.iid (T n) (nizkSingleIter P N n x crs))
          (fun v ↦ decide ((countTrue v : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ))) ≤ 1 :=
        eventProb_le_one _ _
      calc q * eventProb (FinDist.iid (T n) (nizkSingleIter P N n x crs))
              (fun v ↦ decide ((countTrue v : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ)))
          ≤ q * 1 := mul_le_mul_of_nonneg_left hle1 hq0
        _ ≤ 1 / (10 * pR) := by linarith
        _ ≤ 1 / (20 * pR) + 1 / (10 * pR) := by linarith [show 0 ≤ 1 / (20 * pR) by positivity]
  have hextrap_le :
      eventProb ((FinDist.uniform (BitString (P.simRandLen n))).bind fun r ↦
        let crs := (P.sim n x r).1
        (N n x crs).bind fun r' ↦ D n (x, crs, (P.sim n x r').2)) id ≤
      1 / (20 * pR) + 1 / (10 * pR) := by
    rw [eventProb_bind]
    calc ∑ r : BitString (P.simRandLen n),
          (FinDist.uniform (BitString (P.simRandLen n))).prob r *
            eventProb ((N n x (P.sim n x r).1).bind fun r' ↦
              D n (x, (P.sim n x r).1, (P.sim n x r').2)) id
        ≤ ∑ r : BitString (P.simRandLen n),
            (FinDist.uniform (BitString (P.simRandLen n))).prob r *
              (1 / (20 * pR) + 1 / (10 * pR)) :=
          Finset.sum_le_sum fun r _ ↦
            mul_le_mul_of_nonneg_left (hper_crs_extrap _) ((FinDist.uniform _).nonneg r)
      _ = 1 / (20 * pR) + 1 / (10 * pR) := by
          rw [← Finset.sum_mul, (FinDist.uniform _).sum_eq_one, one_mul]
  have hsim_accept :
      eventProb ((FinDist.uniform (BitString (P.simRandLen n))).bind fun r ↦
        let cp := P.sim n x r
        D n (x, cp.1, cp.2)) id ≤ 1 / (5 * pR) := by
    have hab : _ ≤ 1 / (20 * pR) := (abs_le.mp hstat_diff).2
    have hsum : 1 / (20 * pR) + (1 / (20 * pR) + 1 / (10 * pR)) = 1 / (5 * pR) := by
      field_simp [hp0]; ring
    linarith
  -- Step 2: Lower bound `realAccept` using completeness + Chernoff upper tail on bad CRSs
  let badCRS : BitString (P.crsLen n) → Bool :=
    fun crs ↦ decide (nizkPCrs P N n x crs ≤ 1 / (20 * pR))
  have hcomp := P.completeness n x hx
  have hreal_lower :
      eventProb (P.gen n) badCRS - εc n - 1 / (20 * pR) ≤
        eventProb ((P.gen n).bind fun crs ↦
          (P.pro n crs x).bind fun prf ↦ D n (x, crs, prf)) id := by
    -- Pointwise over `(crs, prf)`: if `badCRS crs`, `ver = true`, and `count ≤ 1.5*n`, `D = true`.
    -- Thus `1 - D ≤ (1 - ver) + (badCRS ∧ 1.5*n < count) + (1 - badCRS)`, wait:
    -- `badCRS - D ≤ (1 - ver) + (badCRS ∧ 1.5*n < count)`!
    have hpt : ∀ crs : BitString (P.crsLen n), ∀ prf : BitString (P.prfLen n),
        (if badCRS crs then (1 : ℝ) else 0) - eventProb (D n (x, crs, prf)) id ≤
          (if !P.ver n crs x prf then (1 : ℝ) else 0) +
          (if badCRS crs then
            eventProb (FinDist.iid (T n) (nizkSingleIter P N n x crs))
              (fun v ↦ decide ((3 / 2 : ℝ) * (n : ℝ) < (countTrue v : ℝ)))
          else 0) := by
      intro crs prf
      have hD_eq : eventProb (D n (x, crs, prf)) id =
          if P.ver n crs x prf then
            eventProb (FinDist.iid (T n) (nizkSingleIter P N n x crs))
              (fun v ↦ decide ((countTrue v : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ)))
          else 0 := by
        simp only [D, nizkDistinguisher, eventProb_bind, eventProb_pure_id]
        have heq_dec : (fun v : Fin (T n) → Bool ↦ decide (2 * countTrue v ≤ 3 * n)) =
            (fun v ↦ decide ((countTrue v : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ))) := by
          funext v
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]
          constructor
          · intro h
            have h' : (2 : ℝ) * (countTrue v : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast h
            linarith
          · intro h
            have h' : (2 : ℝ) * (countTrue v : ℝ) ≤ 3 * (n : ℝ) := by linarith
            exact_mod_cast h'
        have hsum_eq :
            (∑ v : Fin (T n) → Bool,
                (FinDist.iid (T n) (nizkSingleIter P N n x crs)).prob v *
                  (if decide (2 * countTrue v ≤ 3 * n) = true then (1 : ℝ) else 0)) =
              eventProb (FinDist.iid (T n) (nizkSingleIter P N n x crs))
                (fun v ↦ decide ((countTrue v : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ))) := by
          simp only [eventProb]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          have hd : decide (2 * countTrue v ≤ 3 * n) =
              decide ((countTrue v : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ)) := congrFun heq_dec v
          rw [hd]
          by_cases h : decide ((countTrue v : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ)) = true <;> simp [h]
        by_cases hv : P.ver n crs x prf = true
        · simp only [hv, ↓reduceIte, Bool.and_true, hsum_eq]
        · simp [hv]
      have hsplit : eventProb (FinDist.iid (T n) (nizkSingleIter P N n x crs))
            (fun v ↦ decide ((countTrue v : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ))) =
          1 - eventProb (FinDist.iid (T n) (nizkSingleIter P N n x crs))
            (fun v ↦ decide ((3 / 2 : ℝ) * (n : ℝ) < (countTrue v : ℝ))) := by
        have hc := eventProb_compl (FinDist.iid (T n) (nizkSingleIter P N n x crs))
          (fun v ↦ decide ((3 / 2 : ℝ) * (n : ℝ) < (countTrue v : ℝ)))
        have heq :
            (fun (v : Fin (T n) → Bool) ↦
                !(decide ((3 / 2 : ℝ) * (n : ℝ) < (countTrue v : ℝ)))) =
              (fun (v : Fin (T n) → Bool) ↦
                decide ((countTrue v : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ))) := by
          funext v; by_cases h : (3 / 2 : ℝ) * (n : ℝ) < (countTrue v : ℝ) <;> simp [h, not_lt.mp]
        rw [heq] at hc
        linarith
      by_cases hbad : badCRS crs = true <;> by_cases hv : P.ver n crs x prf = true
      · simp [hbad, hv, hD_eq, hsplit]
      · simp only [hbad, hv, hD_eq, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
        linarith [eventProb_nonneg (FinDist.iid (T n) (nizkSingleIter P N n x crs))
          (fun v ↦ decide ((3 / 2 : ℝ) * (n : ℝ) < (countTrue v : ℝ)))]
      · simp only [hbad, hv, hD_eq, ↓reduceIte, Bool.false_eq_true, Bool.not_true]
        linarith [eventProb_nonneg (FinDist.iid (T n) (nizkSingleIter P N n x crs))
          (fun v ↦ decide ((countTrue v : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ)))]
      · simp [hbad, hv, hD_eq]
    have hbad_chern : ∀ crs : BitString (P.crsLen n), badCRS crs = true →
        eventProb (FinDist.iid (T n) (nizkSingleIter P N n x crs))
          (fun v ↦ decide ((3 / 2 : ℝ) * (n : ℝ) < (countTrue v : ℝ))) ≤
        1 / (20 * pR) := by
      intro crs hbad
      let q := nizkPCrs P N n x crs
      have hq0 : 0 ≤ q := (nizkSingleIter P N n x crs).nonneg true
      have hq1 : q ≤ 1 := nizkSingleIter_prob_le_one P N n x crs
      have hqMax : q ≤ 1 / (20 * pR) := by simpa [badCRS, q] using hbad
      have hmono :
          eventProb (FinDist.iid (T n) (nizkSingleIter P N n x crs))
              (fun v ↦ decide ((3 / 2 : ℝ) * (n : ℝ) < (countTrue v : ℝ))) ≤
            eventProb (FinDist.iid (T n) (FinDist.bernoulli q hq0 hq1))
              (fun v ↦ decide ((3 / 2 : ℝ) * (T n : ℝ) * (1 / (20 * pR)) ≤
                (countTrue v : ℝ))) := by
        rw [← nizkSingleIter_eq_bernoulli P N n x crs]
        exact eventProb_mono _ _ _ fun v hv ↦ by
          simp only [decide_eq_true_eq] at hv ⊢
          have hT_eq : (T n : ℝ) = 20 * (n : ℝ) * pR := by dsimp only [T, pR]; push_cast; ring
          rw [hT_eq]
          have hmul :
              (3 / 2 : ℝ) * (20 * (n : ℝ) * pR) * (1 / (20 * pR)) = (3 / 2 : ℝ) * (n : ℝ) := by
            field_simp [hp0]
          linarith
      have hchern := chernoff_mult_above_half (T n) hq0 hq1 hqMax (by positivity)
      have hexp_le : Real.exp (-((T n : ℝ) * (1 / (20 * pR)) / 24)) ≤
          Real.exp (-((n : ℝ) / 24)) := by
        rw [Real.exp_le_exp]
        have hT_eq : (T n : ℝ) = 20 * (n : ℝ) * pR := by dsimp only [T, pR]; push_cast; ring
        rw [hT_eq]
        have hmul : 20 * (n : ℝ) * pR * (1 / (20 * pR)) = (n : ℝ) := by
          field_simp [hp0]
        rw [hmul]
      exact le_trans hmono (le_trans hchern (le_trans hexp_le hexp_24))
    have hsum_pt :
        eventProb (P.gen n) badCRS -
          eventProb ((P.gen n).bind fun crs ↦
            (P.pro n crs x).bind fun prf ↦ D n (x, crs, prf)) id ≤
          (1 - eventProb ((P.gen n).bind fun crs ↦
            (P.pro n crs x).bind fun prf ↦ FinDist.pure (P.ver n crs x prf)) id) +
          1 / (20 * pR) := by
      have h1 :
          eventProb (P.gen n) badCRS -
            eventProb ((P.gen n).bind fun crs ↦
              (P.pro n crs x).bind fun prf ↦ D n (x, crs, prf)) id =
            ∑ crs : BitString (P.crsLen n), (P.gen n).prob crs *
              ∑ prf : BitString (P.prfLen n), (P.pro n crs x).prob prf *
                ((if badCRS crs then (1 : ℝ) else 0) - eventProb (D n (x, crs, prf)) id) := by
        simp_rw [eventProb_bind]
        simp only [eventProb]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun crs _ ↦ ?_
        have hpro : (if badCRS crs = true then (P.gen n).prob crs else 0) =
            (P.gen n).prob crs * ∑ prf : BitString (P.prfLen n),
              (P.pro n crs x).prob prf * (if badCRS crs then (1 : ℝ) else 0) := by
          rw [← Finset.sum_mul, (P.pro n crs x).sum_eq_one, one_mul]
          by_cases hb : badCRS crs = true <;> simp [hb]
        rw [hpro, ← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun prf _ ↦ by ring
      have h2 :
          ∑ crs : BitString (P.crsLen n), (P.gen n).prob crs *
              ∑ prf : BitString (P.prfLen n), (P.pro n crs x).prob prf *
                ((if badCRS crs then (1 : ℝ) else 0) - eventProb (D n (x, crs, prf)) id) ≤
            ∑ crs : BitString (P.crsLen n), (P.gen n).prob crs *
              ∑ prf : BitString (P.prfLen n), (P.pro n crs x).prob prf *
                ((if !P.ver n crs x prf then (1 : ℝ) else 0) +
                  (if badCRS crs then
                    eventProb (FinDist.iid (T n) (nizkSingleIter P N n x crs))
                      (fun v ↦ decide ((3 / 2 : ℝ) * (n : ℝ) < (countTrue v : ℝ)))
                  else 0)) := by
        refine Finset.sum_le_sum fun crs _ ↦
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun prf _ ↦
            mul_le_mul_of_nonneg_left (hpt crs prf) ((P.pro n crs x).nonneg prf))
            ((P.gen n).nonneg crs)
      have h3 :
          ∑ crs : BitString (P.crsLen n), (P.gen n).prob crs *
              ∑ prf : BitString (P.prfLen n), (P.pro n crs x).prob prf *
                ((if !P.ver n crs x prf then (1 : ℝ) else 0) +
                  (if badCRS crs then
                    eventProb (FinDist.iid (T n) (nizkSingleIter P N n x crs))
                      (fun v ↦ decide ((3 / 2 : ℝ) * (n : ℝ) < (countTrue v : ℝ)))
                  else 0)) ≤
            (1 - eventProb ((P.gen n).bind fun crs ↦
              (P.pro n crs x).bind fun prf ↦ FinDist.pure (P.ver n crs x prf)) id) +
              1 / (20 * pR) := by
        have hsplit_sum :
            ∑ crs : BitString (P.crsLen n), (P.gen n).prob crs *
                ∑ prf : BitString (P.prfLen n), (P.pro n crs x).prob prf *
                  ((if !P.ver n crs x prf then (1 : ℝ) else 0) +
                    (if badCRS crs then
                      eventProb (FinDist.iid (T n) (nizkSingleIter P N n x crs))
                        (fun v ↦ decide ((3 / 2 : ℝ) * (n : ℝ) < (countTrue v : ℝ)))
                    else 0)) =
              (∑ crs : BitString (P.crsLen n), (P.gen n).prob crs *
                ∑ prf : BitString (P.prfLen n), (P.pro n crs x).prob prf *
                  (if !P.ver n crs x prf then (1 : ℝ) else 0)) +
              (∑ crs : BitString (P.crsLen n), (P.gen n).prob crs *
                (if badCRS crs then
                  eventProb (FinDist.iid (T n) (nizkSingleIter P N n x crs))
                    (fun v ↦ decide ((3 / 2 : ℝ) * (n : ℝ) < (countTrue v : ℝ)))
                else 0)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun crs _ ↦ ?_
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (P.pro n crs x).sum_eq_one,
            one_mul]
          ring
        rw [hsplit_sum]
        have hver_compl :
            ∑ crs : BitString (P.crsLen n), (P.gen n).prob crs *
                ∑ prf : BitString (P.prfLen n), (P.pro n crs x).prob prf *
                  (if !P.ver n crs x prf then (1 : ℝ) else 0) =
              1 - eventProb ((P.gen n).bind fun crs ↦
                (P.pro n crs x).bind fun prf ↦ FinDist.pure (P.ver n crs x prf)) id := by
          have hcompl := eventProb_compl ((P.gen n).bind fun crs ↦
            (P.pro n crs x).bind fun prf ↦ FinDist.pure (P.ver n crs x prf)) id
          rw [← hcompl]
          simp_rw [eventProb_bind]
          refine Finset.sum_congr rfl fun crs _ ↦ ?_
          congr 1
          refine Finset.sum_congr rfl fun prf _ ↦ ?_
          congr 1
          by_cases hv : P.ver n crs x prf = true <;> simp [hv, eventProb, FinDist.pure]
        have hchern_sum :
            ∑ crs : BitString (P.crsLen n), (P.gen n).prob crs *
                (if badCRS crs then
                  eventProb (FinDist.iid (T n) (nizkSingleIter P N n x crs))
                    (fun v ↦ decide ((3 / 2 : ℝ) * (n : ℝ) < (countTrue v : ℝ)))
                else 0) ≤ 1 / (20 * pR) := by
          calc ∑ crs : BitString (P.crsLen n), (P.gen n).prob crs *
                  (if badCRS crs then
                    eventProb (FinDist.iid (T n) (nizkSingleIter P N n x crs))
                      (fun v ↦ decide ((3 / 2 : ℝ) * (n : ℝ) < (countTrue v : ℝ)))
                  else 0)
              ≤ ∑ crs : BitString (P.crsLen n), (P.gen n).prob crs * (1 / (20 * pR)) := by
                refine Finset.sum_le_sum fun crs _ ↦
                  mul_le_mul_of_nonneg_left ?_ ((P.gen n).nonneg crs)
                by_cases hb : badCRS crs = true
                · simp only [hb, ite_true]; linarith [hbad_chern crs hb]
                · simp only [hb, Bool.false_eq_true, ↓reduceIte]; positivity
            _ = 1 / (20 * pR) := by rw [← Finset.sum_mul, (P.gen n).sum_eq_one, one_mul]
        linarith
      linarith
    linarith
  have hzk_le :
      eventProb ((P.gen n).bind fun crs ↦
          (P.pro n crs x).bind fun prf ↦ D n (x, crs, prf)) id -
        eventProb ((FinDist.uniform (BitString (P.simRandLen n))).bind fun r ↦
          let cp := P.sim n x r
          D n (x, cp.1, cp.2)) id ≤ εzk n :=
    (abs_le.mp (by rw [abs_sub_comm]; exact hzk)).2
  have hfrac : 1 / (20 * pR) + 1 / (5 * pR) = 1 / (4 * pR) := by
    field_simp [hp0]; ring
  linarith

/-! ### Theorem 7 (`thm:nizk-to-owf-wc`) & Corollary 3 (`cor:nizk-to-owf`) -/

/-- Decider acceptance gap from Claim 1 and `(1 - 1/(20p))^(20np) ≤ exp(-n) ≤ 1/(4p)`. -/
lemma nizk_decider_gap {εc εs εzk p : ℝ} (hp : 0 < p)
    (hgap : εc + εs + εzk < 1 - 1 / p)
    {badProb expErr acceptYes acceptNo : ℝ}
    (hbad : badProb ≤ εzk + εc + 1 / (4 * p))
    (hexp : expErr ≤ 1 / (4 * p))
    (hyes : 1 - badProb - expErr ≤ acceptYes)
    (hno : acceptNo ≤ εs) :
    1 / (2 * p) < acceptYes - acceptNo := by
  have hp0 : p ≠ 0 := hp.ne'
  have hcomb : 1 - εzk - εc - 1 / (2 * p) ≤ acceptYes := by
    have hfrac : 1 / (4 * p) + 1 / (4 * p) = 1 / (2 * p) := by
      field_simp [hp0]; ring
    linarith
  have h1 : 1 / p - 1 / (2 * p) = 1 / (2 * p) := by
    field_simp [hp0]; ring
  linarith

/-- **Theorem 7** (`thm:nizk-to-owf-wc`): If `L ∉ ioP/poly` has a non-trivial
`(ε_c, ε_s, ε_zk)`-NIZK with `ε_c + ε_s + ε_zk <_n 1`, then auxiliary-input one-way
functions exist. -/
theorem thm_nizk_to_owf_wc {M : CompModel} (B : CryptoBridges M) (L : Lang)
    (hnot : ¬ M.InIoPpoly L) {εc εs εzk : ℕ → ℝ}
    (P : NIZKProtocol M L εc εs εzk)
    (hnt : NoticeablyLt (fun n ↦ εc n + εs n + εzk n) (fun _ ↦ 1)) :
    AiOWFExists M := by
  by_contra hno
  have hioue : IoUE M := B.impLev_ioue hno
  obtain ⟨p, hp_poly, hp_pos, n₀, hn₀⟩ := hnt
  let pNat : ℕ → ℕ := fun n ↦ max 1 (Nat.ceil (p n))
  have hpNat_pos : ∀ n, 1 ≤ pNat n := fun n ↦ le_max_left 1 _
  have hpNat_ge : ∀ n, p n ≤ (pNat n : ℝ) := fun n ↦
    le_trans (Nat.le_ceil (p n)) (by exact_mod_cast le_max_right 1 (Nat.ceil (p n)))
  have hpNat_poly : PolyBounded (fun n ↦ (pNat n : ℝ)) := by
    obtain ⟨C, hC, d, hbound⟩ := hp_poly
    refine ⟨C + 1, by positivity, d, fun n ↦ ?_⟩
    have hceil : (Nat.ceil (p n) : ℝ) < p n + 1 := Nat.ceil_lt_add_one (hp_pos n).le
    have h1 : (pNat n : ℝ) ≤ max 1 (p n + 1) := by
      simp only [pNat, Nat.cast_max, Nat.cast_one]
      exact max_le_max le_rfl hceil.le
    have hpow : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ d := by
      have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact one_le_pow₀ this
    have hle : max 1 (p n + 1) ≤ (C + 1) * ((n : ℝ) + 1) ^ d := by
      refine max_le (by nlinarith) ?_
      have := hbound n
      nlinarith
    linarith
  let p20 : ℕ → ℝ := fun n ↦ 20 * (pNat n : ℝ)
  have hp20_poly : PolyBounded p20 := hpNat_poly.const_mul (by norm_num)
  have hp20_pos : ∀ n, 0 < p20 n := fun n ↦ by
    have : (1 : ℝ) ≤ pNat n := by exact_mod_cast hpNat_pos n
    simp only [p20]; linarith
  obtain ⟨N, hN_ppt, hN_io⟩ := hioue (nizkCRSSampler P) p20 hp20_poly hp20_pos
  change ∀ n, BitString n → BitString (P.crsLen n) → FinDist (BitString (P.simRandLen n)) at N
  let T : ℕ → ℕ := fun n ↦ 20 * n * pNat n
  have hT_poly : PolyBounded (fun n ↦ (T n : ℝ)) := by
    have h1 : (fun m : ℕ ↦ (T m : ℝ)) = (fun m : ℕ ↦ 20 * ((m : ℝ) * (pNat m : ℝ))) := by
      funext m; dsimp only [T]; rw [Nat.cast_mul, Nat.cast_mul]; norm_num; ring
    rw [h1]
    exact PolyBounded.const_mul
      (PolyBounded.nat_mul hpNat_poly (fun _ ↦ Nat.cast_nonneg _)) (by norm_num)
  let Alg := nizkDecider P N T
  have hAlg_ppt : M.IsNonUniformPPT Alg := nizkDecider_isNonUniformPPT P N hN_ppt T hT_poly
  let D := nizkDistinguisher P N T
  have hD_ppt : M.IsNonUniformPPT D := nizkDistinguisher_isNonUniformPPT P N hN_ppt T hT_poly
  let Ptilde := nizkSoundnessAdv P N T
  have hPtilde_ppt : M.IsNonUniformPPT Ptilde :=
    nizkSoundnessAdv_isNonUniformPPT P N hN_ppt T hT_poly
  obtain ⟨n₁, hn₁⟩ := P.soundness Ptilde hPtilde_ppt
  obtain ⟨n₂, hn₂⟩ := P.zeroKnowledge D hD_ppt
  obtain ⟨n₃, hn₃⟩ := exp_neg_mul_le_inv_poly (show (0 : ℝ) < 1 / 16 by norm_num) hp20_poly hp20_pos
  obtain ⟨n₄, hn₄⟩ := exp_neg_mul_le_inv_poly (show (0 : ℝ) < 1 / 24 by norm_num) hp20_poly hp20_pos
  obtain ⟨n₅, hn₅⟩ := exp_neg_mul_le_inv_poly (show (0 : ℝ) < 1 by norm_num)
    (hpNat_poly.const_mul (by norm_num : (0 : ℝ) < 4)) (fun n ↦ by
      have : (1 : ℝ) ≤ pNat n := by exact_mod_cast hpNat_pos n
      linarith)
  have hnot_bpp : ¬ (∃ (Alg : ∀ n, BitString n → FinDist Bool), M.IsNonUniformPPT Alg ∧
      ∃ (a b p : ℕ → ℝ), PolyBounded p ∧ (∀ n, 0 < p n) ∧
        ∀ n₀ : ℕ, ∃ n ≥ n₀,
          (∀ x : BitString n, L n x = true → a n ≤ (Alg n x).prob true) ∧
          (∀ x : BitString n, L n x = false → (Alg n x).prob true ≤ b n) ∧
          1 / p n ≤ a n - b n) := fun h ↦ hnot (M.ioBPPpoly_subset_ioPpoly L h)
  apply hnot_bpp
  refine ⟨Alg, hAlg_ppt,
    (fun n ↦ 1 - εzk n - εc n - 1 / (2 * (pNat n : ℝ))), εs,
    (fun n ↦ 2 * (pNat n : ℝ)), hpNat_poly.const_mul (by norm_num),
    (fun n ↦ mul_pos (by norm_num) (Nat.cast_pos.mpr (hpNat_pos n))), ?_⟩
  intro m₀
  let M₀ := max (max (max m₀ 1) (max n₀ n₁)) (max (max n₂ n₃) (max n₄ n₅))
  obtain ⟨n, hn_ge, hn_ioue⟩ := hN_io M₀
  have hm₀ : m₀ ≤ n := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_left _ _)) hn_ge
  have hn1 : 1 ≤ n := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_left _ _)) hn_ge
  have hn0' : n₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) hn_ge)
  have hn1' : n₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) hn_ge)
  have hn2' : n₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_right _ _) hn_ge)
  have hn3' : n₃ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_right _ _) hn_ge)
  have hn4' : n₄ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_right _ _) hn_ge)
  have hn5' : n₅ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_trans (le_max_right _ _) hn_ge)
  refine ⟨n, hm₀, ?_, ?_, ?_⟩
  · intro x hx
    have hexp16 : Real.exp (-((n : ℝ) / 16)) ≤ 1 / (20 * (pNat n : ℝ)) := by
      simpa [p20, neg_div, one_div, div_eq_mul_inv, mul_comm] using hn₃ n hn3'
    have hexp24 : Real.exp (-((n : ℝ) / 24)) ≤ 1 / (20 * (pNat n : ℝ)) := by
      simpa [p20, neg_div, one_div, div_eq_mul_inv, mul_comm] using hn₄ n hn4'
    have hexp1 : Real.exp (-(n : ℝ)) ≤ 1 / (4 * (pNat n : ℝ)) := by
      simpa using hn₅ n hn5'
    have hbad := clm_bad_crs P N pNat hpNat_pos n hn1 hexp16 hexp24 x hx (hn_ioue x)
      (hn₂ n hn2' x hx)
    -- When `crs` is not bad, at least one of `T n` iterations accepts with prob `≥ 1 - exp(-n)`.
    let badCRS : BitString (P.crsLen n) → Bool :=
      fun crs ↦ decide (nizkPCrs P N n x crs ≤ 1 / (20 * (pNat n : ℝ)))
    have hAlg_eq : (Alg n x).prob true = eventProb (Alg n x) id := by
      simp [eventProb]
    rw [hAlg_eq]
    have hper_good : ∀ crs : BitString (P.crsLen n), badCRS crs = false →
        1 - Real.exp (-(n : ℝ)) ≤
          eventProb ((FinDist.iid (T n) (nizkSingleIter P N n x crs)).bind fun v ↦
            FinDist.pure (decide (1 ≤ countTrue v))) id := by
      intro crs hnotbad
      have hp_gt : 1 / (20 * (pNat n : ℝ)) < nizkPCrs P N n x crs := by
        simpa [badCRS] using hnotbad
      let q := nizkPCrs P N n x crs
      have hq0 : 0 ≤ q := (nizkSingleIter P N n x crs).nonneg true
      have hq1 : q ≤ 1 := nizkSingleIter_prob_le_one P N n x crs
      have heq_none :
          eventProb ((FinDist.iid (T n) (nizkSingleIter P N n x crs)).bind fun v ↦
              FinDist.pure (decide (1 ≤ countTrue v))) id =
            1 - (1 - q) ^ T n := by
        have hbind :
            eventProb ((FinDist.iid (T n) (nizkSingleIter P N n x crs)).bind fun v ↦
                FinDist.pure (decide (1 ≤ countTrue v))) id =
              eventProb (FinDist.iid (T n) (nizkSingleIter P N n x crs))
                (fun v ↦ decide (1 ≤ countTrue v)) := by
          rw [eventProb_bind]
          simp only [eventProb]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          by_cases h : 1 ≤ countTrue v <;> simp [h, FinDist.pure]
        rw [hbind, nizkSingleIter_eq_bernoulli P N n x crs,
          eventProb_bernoulli_none (T n) hq0 hq1]
      rw [heq_none]
      have hpow_le :
          (1 - q) ^ T n ≤ (1 - 1 / (20 * (pNat n : ℝ))) ^ (n * (20 * pNat n)) := by
        have hT_eq : T n = n * (20 * pNat n) := by simp [T]; ring
        rw [hT_eq]
        exact pow_le_pow_left₀ (by linarith) (by linarith) _
      have hexp_n := one_sub_inv_pow_le_exp_neg (n := n) (m := 20 * pNat n)
        (by have := hpNat_pos n; omega)
      have hcast_eq : ((20 * pNat n : ℕ) : ℝ) = 20 * (pNat n : ℝ) := by push_cast; ring
      rw [hcast_eq] at hexp_n
      linarith
    have hsum_good :
        (1 - Real.exp (-(n : ℝ))) * (1 - eventProb (P.gen n) badCRS) ≤
          eventProb (Alg n x) id := by
      have hcompl := eventProb_compl (P.gen n) badCRS
      have halg_bind : eventProb (Alg n x) id =
          ∑ crs : BitString (P.crsLen n), (P.gen n).prob crs *
            eventProb ((FinDist.iid (T n) (nizkSingleIter P N n x crs)).bind fun v ↦
              FinDist.pure (decide (1 ≤ countTrue v))) id := by
        simp [Alg, nizkDecider, eventProb_bind]
      rw [halg_bind, ← hcompl]
      have hexp_nonneg : 0 ≤ 1 - Real.exp (-(n : ℝ)) := by
        have : Real.exp (-(n : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
        linarith
      calc (1 - Real.exp (-(n : ℝ))) * eventProb (P.gen n) (fun crs ↦ !badCRS crs)
          = ∑ crs : BitString (P.crsLen n), (P.gen n).prob crs *
              (if !badCRS crs then 1 - Real.exp (-(n : ℝ)) else 0) := by
            simp only [eventProb, Finset.mul_sum]
            refine Finset.sum_congr rfl fun crs _ ↦ ?_
            by_cases hb : badCRS crs = true <;> simp [hb]; ring
        _ ≤ ∑ crs : BitString (P.crsLen n), (P.gen n).prob crs *
              eventProb ((FinDist.iid (T n) (nizkSingleIter P N n x crs)).bind fun v ↦
                FinDist.pure (decide (1 ≤ countTrue v))) id := by
            refine Finset.sum_le_sum fun crs _ ↦
              mul_le_mul_of_nonneg_left ?_ ((P.gen n).nonneg crs)
            by_cases hb : badCRS crs = true
            · simp only [hb]; exact eventProb_nonneg _ _
            · have hbf : badCRS crs = false := by cases hbc : badCRS crs <;> simp_all
              simp [hbf, hper_good crs hbf]
    have hdrop : 1 - eventProb (P.gen n) badCRS - Real.exp (-(n : ℝ)) ≤
        (1 - Real.exp (-(n : ℝ))) * (1 - eventProb (P.gen n) badCRS) := by
      have hge0 : 0 ≤ eventProb (P.gen n) badCRS := eventProb_nonneg _ _
      have hexp0 : 0 ≤ Real.exp (-(n : ℝ)) := (Real.exp_pos _).le
      nlinarith
    have hp_pos' : 0 < (pNat n : ℝ) := Nat.cast_pos.mpr (hpNat_pos n)
    have hfrac :
        1 / (4 * (pNat n : ℝ)) + 1 / (4 * (pNat n : ℝ)) = 1 / (2 * (pNat n : ℝ)) := by
      field_simp [hp_pos'.ne']; ring
    linarith
  · intro x hx
    have hAlg_eq : (Alg n x).prob true = eventProb (Alg n x) id := by
      unfold eventProb; simp
    rw [hAlg_eq]
    -- On `x ∉ L`, `Alg` accepts iff `Ptilde` outputs an accepting proof
    have hsound := hn₁ n hn1' x hx
    have heq_sound :
        eventProb (Alg n x) id =
          eventProb ((P.gen n).bind fun crs ↦
            (Ptilde n (x, crs)).bind fun prf ↦ FinDist.pure (P.ver n crs x prf)) id := by
      dsimp only [Alg, nizkDecider, Ptilde, nizkSoundnessAdv]
      rw [eventProb_bind, eventProb_bind]
      refine Finset.sum_congr rfl fun crs _ ↦ ?_
      congr 1
      rw [FinDist.bind_assoc]
      simp_rw [FinDist.pure_bind]
      -- Both sides equal `1 - (1 - nizkPCrs P N n x crs) ^ T n`, or directly via `countTrue`
      have h1 :
          eventProb ((FinDist.iid (T n) (nizkSingleIter P N n x crs)).bind fun v ↦
              FinDist.pure (decide (1 ≤ countTrue v))) id =
            1 - (1 - nizkPCrs P N n x crs) ^ T n := by
        have hb :
            eventProb ((FinDist.iid (T n) (nizkSingleIter P N n x crs)).bind fun v ↦
                FinDist.pure (decide (1 ≤ countTrue v))) id =
              eventProb (FinDist.iid (T n) (nizkSingleIter P N n x crs))
                (fun v ↦ decide (1 ≤ countTrue v)) := by
          rw [eventProb_bind]
          simp only [eventProb]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          by_cases h : 1 ≤ countTrue v <;> simp [h, FinDist.pure]
        rw [hb, nizkSingleIter_eq_bernoulli P N n x crs]
        exact eventProb_bernoulli_none (T n) ((nizkSingleIter P N n x crs).nonneg true)
          (nizkSingleIter_prob_le_one P N n x crs)
      have h2 :
          eventProb ((FinDist.iid (T n) ((N n x crs).bind fun r' ↦
                FinDist.pure (P.sim n x r').2)).bind fun v ↦
              FinDist.pure (P.ver n crs x (if h : 0 < T n then
                (List.ofFn v).find? (P.ver n crs x) |>.getD (v ⟨0, h⟩) else fun _ ↦ false)))
              id =
            1 - (1 - nizkPCrs P N n x crs) ^ T n := by
        have hTpos : 0 < T n := by dsimp only [T]; have := hpNat_pos n; nlinarith
        have hcompl_v : ∀ v : Fin (T n) → BitString (P.prfLen n),
            P.ver n crs x (if h : 0 < T n then
              (List.ofFn v).find? (P.ver n crs x) |>.getD (v ⟨0, h⟩) else fun _ ↦ false) =
            decide (∃ i : Fin (T n), P.ver n crs x (v i) = true) := by
          intro v
          simp only [hTpos, ↓reduceDIte]
          cases hfind : (List.ofFn v).find? (P.ver n crs x) with
          | some prf =>
            have hmem : prf ∈ List.ofFn v := List.mem_of_find?_eq_some hfind
            have hver : P.ver n crs x prf = true := List.find?_some hfind
            obtain ⟨i, hi⟩ := List.mem_ofFn.mp hmem
            rw [Option.getD_some, hver]
            symm
            exact decide_eq_true ⟨i, by simpa [hi] using hver⟩
          | none =>
            have hnone : ∀ prf ∈ List.ofFn v, P.ver n crs x prf = false := by
              intro prf hmem
              have := List.find?_eq_none.mp hfind prf hmem
              cases h : P.ver n crs x prf <;> simp_all
            have h0 := hnone (v ⟨0, hTpos⟩) (List.mem_ofFn.mpr ⟨⟨0, hTpos⟩, rfl⟩)
            rw [Option.getD_none, h0]
            symm
            rw [decide_eq_false_iff_not]
            rintro ⟨i, hi⟩
            have := hnone (v i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
            simp_all
        have hbind2 :
            eventProb ((FinDist.iid (T n) ((N n x crs).bind fun r' ↦
                  FinDist.pure (P.sim n x r').2)).bind fun v ↦
                FinDist.pure (P.ver n crs x (if h : 0 < T n then
                  (List.ofFn v).find? (P.ver n crs x) |>.getD (v ⟨0, h⟩) else fun _ ↦ false)))
                id =
              eventProb (FinDist.iid (T n) ((N n x crs).bind fun r' ↦
                  FinDist.pure (P.sim n x r').2))
                (fun v ↦ decide (∃ i : Fin (T n), P.ver n crs x (v i) = true)) := by
          simp only [eventProb_bind]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          simp only [eventProb, FinDist.pure, hcompl_v v]
          by_cases h : decide (∃ i : Fin (T n), P.ver n crs x (v i) = true) = true <;> simp [h]
        -- Relate `FinDist.iid (T n) ((N n x crs).bind ...)` to `nizkSingleIter`:
        -- Probability that all `T n` samples fail `P.ver` is `(1 - nizkPCrs)^T n`.
        have hcompl_all := eventProb_compl
          (FinDist.iid (T n) ((N n x crs).bind fun r' ↦ FinDist.pure (P.sim n x r').2))
          (fun v ↦ decide (∃ i : Fin (T n), P.ver n crs x (v i) = true))
        have hprod_false :
            eventProb (FinDist.iid (T n) ((N n x crs).bind fun r' ↦
                  FinDist.pure (P.sim n x r').2))
                (fun v ↦ !(decide (∃ i : Fin (T n), P.ver n crs x (v i) = true))) =
              (1 - nizkPCrs P N n x crs) ^ T n := by
          have heq_f :
              eventProb (FinDist.iid (T n) ((N n x crs).bind fun r' ↦
                    FinDist.pure (P.sim n x r').2))
                  (fun v ↦ !(decide (∃ i : Fin (T n), P.ver n crs x (v i) = true))) =
                ∑ v : Fin (T n) → BitString (P.prfLen n),
                  ∏ i : Fin (T n),
                    (if P.ver n crs x (v i) = false then
                      ((N n x crs).bind fun r' ↦ FinDist.pure (P.sim n x r').2).prob (v i)
                    else 0) := by
            simp only [eventProb, FinDist.iid]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            by_cases hall : ∀ i : Fin (T n), P.ver n crs x (v i) = false
            · have hnot : ¬ (∃ i : Fin (T n), P.ver n crs x (v i) = true) := by
                rintro ⟨i, hi⟩; have := hall i; simp_all
              simp only [hnot, decide_false, Bool.not_false, ↓reduceIte]
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              simp [hall i]
            · have hex : ∃ i : Fin (T n), P.ver n crs x (v i) = true := by
                by_contra hno
                apply hall
                intro i
                cases hv : P.ver n crs x (v i)
                · rfl
                · exact False.elim (hno ⟨i, hv⟩)
              simp only [hex, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              obtain ⟨i, hi⟩ := hex
              symm
              exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
          rw [heq_f, ← Fintype.prod_sum (fun (i : Fin (T n)) (prf : BitString (P.prfLen n)) ↦
            if P.ver n crs x prf = false then
              ((N n x crs).bind fun r' ↦ FinDist.pure (P.sim n x r').2).prob prf
            else 0)]
          have hsingle_false :
              ∑ prf : BitString (P.prfLen n),
                  (if P.ver n crs x prf = false then
                    ((N n x crs).bind fun r' ↦ FinDist.pure (P.sim n x r').2).prob prf
                  else 0) =
                1 - nizkPCrs P N n x crs := by
            have h1 := eventProb_compl
              ((N n x crs).bind fun r' ↦ FinDist.pure (P.sim n x r').2)
              (fun prf ↦ P.ver n crs x prf)
            have hpc : nizkPCrs P N n x crs =
                eventProb ((N n x crs).bind fun r' ↦ FinDist.pure (P.sim n x r').2)
                  (fun prf ↦ P.ver n crs x prf) := by
              simp only [nizkPCrs, nizkSingleIter, FinDist.bind, FinDist.pure, eventProb]
              simp only [mul_ite, mul_one, mul_zero]
              have hpush : (∑ prf : BitString (P.prfLen n),
                  if P.ver n crs x prf = true then
                    ∑ r' : BitString (P.simRandLen n),
                      if prf = (P.sim n x r').2 then (N n x crs).prob r' else 0
                  else 0) =
                  ∑ prf : BitString (P.prfLen n), ∑ r' : BitString (P.simRandLen n),
                    if P.ver n crs x prf = true ∧ prf = (P.sim n x r').2 then
                      (N n x crs).prob r' else 0 := by
                refine Finset.sum_congr rfl fun prf _ ↦ ?_
                by_cases hv : P.ver n crs x prf = true <;> simp [hv]
              rw [hpush, Finset.sum_comm]
              refine Finset.sum_congr rfl fun r' _ ↦ ?_
              have heq : (∑ prf : BitString (P.prfLen n),
                  if P.ver n crs x prf = true ∧ prf = (P.sim n x r').2 then
                    (N n x crs).prob r' else 0) =
                  if true = P.ver n crs x (P.sim n x r').2 then (N n x crs).prob r' else 0 := by
                by_cases hv : P.ver n crs x (P.sim n x r').2 = true
                · simp only [hv, ↓reduceIte]
                  rw [Finset.sum_eq_single (P.sim n x r').2]
                  · simp [hv]
                  · intro prf _ hne; simp [hne]
                  · intro h; exact False.elim (h (Finset.mem_univ _))
                · simp only [hv]
                  refine Finset.sum_eq_zero fun prf _ ↦ ?_
                  by_cases hp : prf = (P.sim n x r').2
                  · subst hp; simp [hv]
                  · simp [hp]
              rw [heq]
            rw [hpc, ← h1]
            refine Finset.sum_congr rfl fun prf _ ↦ ?_
            by_cases hv : P.ver n crs x prf = true <;> simp [hv]
          simp [hsingle_false]
        linarith
      exact h1.trans h2.symm
    rw [heq_sound]
    exact hsound
  · have hp_pos' : 0 < (pNat n : ℝ) := Nat.cast_pos.mpr (hpNat_pos n)
    have hgap_p : εc n + εs n + εzk n < 1 - 1 / p n := hn₀ n hn0'
    have hp_le : 1 / (pNat n : ℝ) ≤ 1 / p n :=
      one_div_le_one_div_of_le (hp_pos n) (hpNat_ge n)
    have hgap : εc n + εs n + εzk n < 1 - 1 / (pNat n : ℝ) := by linarith
    have hdec := nizk_decider_gap hp_pos' hgap le_rfl le_rfl le_rfl le_rfl
    have hfrac : 1 / (4 * (pNat n : ℝ)) + 1 / (4 * (pNat n : ℝ)) = 1 / (2 * (pNat n : ℝ)) := by
      field_simp [hp_pos'.ne']; ring
    linarith

/-- **Corollary 3** (`cor:nizk-to-owf`): Suppose `NP ⊈ ioP/poly` and every `L ∈ NP` has a
non-trivial `(ε_c, ε_s, ε_zk)`-NIZK with `ε_c + ε_s + ε_zk <_n 1` and a decision-to-inversion
reduction. Then standard one-way functions exist. -/
theorem cor_nizk_to_owf {M : CompModel} (B : CryptoBridges M)
    (hNP_hard : ∃ L : Lang, M.InNP L ∧ ¬ M.InIoPpoly L)
    (hNIZK : ∀ L : Lang, M.InNP L →
      ∃ (εc εs εzk : ℕ → ℝ), Nonempty (NIZKProtocol M L εc εs εzk) ∧
        NoticeablyLt (fun n ↦ εc n + εs n + εzk n) (fun _ ↦ 1))
    (hDTI : ∀ L : Lang, M.InNP L → HasDTIReduction M L) :
    OWFExists M := by
  obtain ⟨L, hL_NP, hL_not⟩ := hNP_hard
  obtain ⟨εc, εs, εzk, ⟨P⟩, hnt⟩ := hNIZK L hL_NP
  have hai : AiOWFExists M := thm_nizk_to_owf_wc B L hL_not P hnt
  exact B.lmp_aiowf_dti_to_owf hai hDTI

end Papers.arxiv_2602_17651

end
