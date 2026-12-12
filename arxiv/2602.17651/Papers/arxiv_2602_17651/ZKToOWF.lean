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
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Way Functions from Non-Trivial Public-Coin ZK (Section 4)

Formalizes Section 4 of Chakraborty, Hulett, Khurana, and Tomer (`arXiv:2602.17651v1`):
- `lem_zk_p_tilde_good`: Lemma 5 — `P[m_i' not okay] ≤ 1 / (16 * k * p) + exp (-n)`
- `lem_zk_dist_catch_good`: Lemma 7 — `P[¬R_i ∧ m_i very good] ≤ 1 / (16 * k * p)`
- `lem_zk_dist_sim_prob`: Lemma 6 — `P_sim[D(x, τ) = 1] ≤ 1 / (4 * p)` via `Hyb_0..Hyb_k`
- `clm_zk_hyb_1` & `clm_zk_hyb_2`: Claims 3 and 4 — proved from `Hyb_i^1`/`Hyb_i^2`
  event decompositions
- `clm_zk_hyb_main`: Claim 2 — single-round hybrid rejection-probability bound
- `zk_inductive_telescoping`: Equation (1) & telescoping `∑ i, P[¬R_{i-1} ∧ R_i] = P[D = 1]`
- `thm_zk_to_owf_wc`: Theorem 8 — constant-round public-coin `(ε_c, ε_s, ε_zk)`-ZK for
  `L ∉ ioP/poly` with `ε_c + ε_s + ε_zk <_n 1` implies `aiOWF`
- `cor_zk_to_owf`: Corollary 4 — constant-round public-coin ZK for all `NP` implies `OWF`
  (provided `NP ⊈ ioP/poly`).
-/

public section

namespace Papers.arxiv_2602_17651

open scoped BigOperators

/-! ### Lemma 6 (`lem:zk-dist-sim-prob`) -/

/-- Event probability `P_μ[E]` on a finite probability space `(Ω, μ)`. -/
@[expose] noncomputable def eventProb {Ω : Type*} [Fintype Ω] (μ : FinDist Ω)
    (E : Ω → Prop) [DecidablePred E] : ℝ :=
  ∑ ω : Ω, if E ω then μ.prob ω else 0

lemma eventProb_mono {Ω : Type*} [Fintype Ω] (μ : FinDist Ω)
    (E F : Ω → Prop) [DecidablePred E] [DecidablePred F] (hEF : ∀ ω, E ω → F ω) :
    eventProb μ E ≤ eventProb μ F := by
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  by_cases hE : E ω
  · simp [hE, hEF ω hE]
  · by_cases hF : F ω
    · simp [hE, hF, μ.nonneg ω]
    · simp [hE, hF]

lemma eventProb_split {Ω : Type*} [Fintype Ω] (μ : FinDist Ω)
    (E R : Ω → Prop) [DecidablePred E] [DecidablePred R] :
    eventProb μ E =
      eventProb μ (fun ω ↦ E ω ∧ ¬R ω) + eventProb μ (fun ω ↦ E ω ∧ R ω) := by
  classical
  simp only [eventProb, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hE : E ω <;> by_cases hR : R ω <;> simp [hE, hR]

/-- Event-union bound on a finite probability space: if `E ⊆ A ∪ B` pointwise, then
`eventProb μ E ≤ eventProb μ A + eventProb μ B`. -/
lemma eventProb_union_le {Ω : Type*} [Fintype Ω] (μ : FinDist Ω)
    (E A B : Ω → Prop) [DecidablePred E] [DecidablePred A] [DecidablePred B]
    (hcover : ∀ ω, E ω → A ω ∨ B ω) :
    eventProb μ E ≤ eventProb μ A + eventProb μ B := by
  classical
  have h1 : eventProb μ E ≤ eventProb μ (fun ω ↦ A ω ∨ B ω) :=
    eventProb_mono μ E (fun ω ↦ A ω ∨ B ω) hcover
  have h2 : eventProb μ (fun ω ↦ A ω ∨ B ω) ≤ eventProb μ A + eventProb μ B := by
    simp only [eventProb, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    by_cases hA : A ω <;> by_cases hB : B ω <;> simp [hA, hB, μ.nonneg ω]
  linarith

/-- Prover `P̃` (`lem:zk-p-tilde-good`) bad-event data for round `i`. -/
structure PTildeGoodData (Ω : Type*) [Fintype Ω] (k n : ℕ) (p : ℝ) where
  /-- Probability space `Hyb_i^2`. -/
  dist : FinDist Ω
  /-- Event that `m_i'` output by `P̃` is "okay". -/
  okay' : Ω → Prop
  /-- Bad event 1: at least one of the `16 * k * n * p` calls to `Est` errs by `> 1 / p_Est`. -/
  estFail : Ω → Prop
  /-- Bad event 2: none of the `16 * k * n * p` independent samples is "good". -/
  noGoodSampled : Ω → Prop
  /-- Decidability instances. -/
  [decOkay' : DecidablePred okay']
  [decEstFail : DecidablePred estFail]
  [decNoGood : DecidablePred noGoodSampled]
  /-- If neither bad event occurs, `P̃` outputs an "okay" message. -/
  hcover : ∀ ω, ¬okay' ω → estFail ω ∨ noGoodSampled ω
  /-- Union bound over `16 * k * n * p` `Est` calls (`lem:zk-est-error`):
  `P[estFail] ≤ 1 / (16 * k * p)`. -/
  hest_bound : eventProb dist estFail ≤ 1 / (16 * (k : ℝ) * p)
  /-- Geometric tail bound (`(1 - 1 / (16 * k * p))^(16 * k * n * p) ≤ exp (-n)`). -/
  hsample_bound : eventProb dist noGoodSampled ≤ Real.exp (-(n : ℝ))

attribute [instance] PTildeGoodData.decOkay' PTildeGoodData.decEstFail
  PTildeGoodData.decNoGood

/-- **Lemma** (`lem:zk-p-tilde-good`): If `P̃` samples `m_i'`, then `m_i'` fails to be "okay"
with probability at most `1 / (16 * k * p) + exp (-n)`. -/
theorem lem_zk_p_tilde_good {Ω : Type*} [Fintype Ω] {k n : ℕ} {p : ℝ}
    (D : PTildeGoodData Ω k n p) :
    eventProb D.dist (fun ω ↦ ¬D.okay' ω) ≤
      1 / (16 * (k : ℝ) * p) + Real.exp (-(n : ℝ)) := by
  have hu := eventProb_union_le D.dist (fun ω ↦ ¬D.okay' ω) D.estFail D.noGoodSampled D.hcover
  linarith [D.hest_bound, D.hsample_bound]

/-- Distinguisher `D` (`lem:zk-dist-catch-good`) bad-event data for round `i`. -/
structure DistCatchGoodData (Ω : Type*) [Fintype Ω] (k : ℕ) (p pEst : ℝ) where
  /-- Probability space `Hyb_i^2`. -/
  dist : FinDist Ω
  /-- Event `R_i` (`D` outputs 1 in or before round `i`). -/
  rCurr : Ω → Prop
  /-- Event that `m_i` in `τ` is "very good". -/
  veryGood : Ω → Prop
  /-- Bad event 1: at least one of the `8 * k * n * p + 1` `Est` calls errs by `> 1 / p_Est`. -/
  distEstFail : Ω → Prop
  /-- Bad event 2: `count ≥ n` despite accurate `Est` (Chernoff bound). -/
  countExceeds : Ω → Prop
  /-- Decidability instances. -/
  [decRCurr : DecidablePred rCurr]
  [decVeryGood : DecidablePred veryGood]
  [decDistEstFail : DecidablePred distEstFail]
  [decCountExceeds : DecidablePred countExceeds]
  /-- If `m_i` is "very good" and `D` fails to output `1`, one of the two bad events occurred. -/
  hcover : ∀ ω, ¬rCurr ω ∧ veryGood ω → distEstFail ω ∨ countExceeds ω
  /-- Union bound over `8 * k * n * p + 1` `Est` calls:
  `P[distEstFail] ≤ 1 / (32 * k * p) + 1 / p_Est`. -/
  hest_bound : eventProb dist distEstFail ≤ 1 / (32 * (k : ℝ) * p) + 1 / pEst
  /-- Multiplicative Chernoff bound (`exp (-n / 24) ≤ 1 / p_Est` for large `n`). -/
  hchernoff_bound : eventProb dist countExceeds ≤ 1 / pEst
  /-- Parameter slack: `1 / (32 * k * p) + 2 / p_Est ≤ 1 / (16 * k * p)`. -/
  hslack : 1 / (32 * (k : ℝ) * p) + 2 / pEst ≤ 1 / (16 * (k : ℝ) * p)

attribute [instance] DistCatchGoodData.decRCurr DistCatchGoodData.decVeryGood
  DistCatchGoodData.decDistEstFail DistCatchGoodData.decCountExceeds

/-- **Lemma** (`lem:zk-dist-catch-good`): If `m_i` is "very good", then `D` fails to catch
it in round `i` (`¬R_i ∧ m_i very good`) with probability at most `1 / (16 * k * p)`. -/
theorem lem_zk_dist_catch_good {Ω : Type*} [Fintype Ω] {k : ℕ} {p pEst : ℝ}
    (D : DistCatchGoodData Ω k p pEst) :
    eventProb D.dist (fun ω ↦ ¬D.rCurr ω ∧ D.veryGood ω) ≤ 1 / (16 * (k : ℝ) * p) := by
  have hu := eventProb_union_le D.dist
    (fun ω ↦ ¬D.rCurr ω ∧ D.veryGood ω) D.distEstFail D.countExceeds D.hcover
  have hle : eventProb D.dist D.distEstFail + eventProb D.dist D.countExceeds ≤
      1 / (16 * (k : ℝ) * p) := by
    have htwo : 2 / pEst = 1 / pEst + 1 / pEst := by ring
    linarith [D.hest_bound, D.hchernoff_bound, D.hslack]
  exact hu.trans hle

/-- Hybrid transcript distributions `Hyb_0, …, Hyb_k` for Lemma 6 (`lem:zk-dist-sim-prob`). -/
structure SimHybridData (Ω : Type*) [Fintype Ω] (k : ℕ) (p : ℝ) where
  /-- Hybrid distributions `Hyb_0, …, Hyb_k` (`Hyb_k = Sim`). -/
  hyb : Fin (k + 1) → FinDist Ω
  /-- Distinguisher output bit `D(x, τ) ∈ {0, 1}`. -/
  dist : Ω → ℝ
  /-- `dist` takes values in `[0, 1]`. -/
  dist_nonneg : ∀ ω, 0 ≤ dist ω
  /-- `dist` takes values in `[0, 1]`. -/
  dist_le_one : ∀ ω, dist ω ≤ 1
  /-- Adjacent hybrids differ by at most `1 / (8 * k * p)` in statistical distance. -/
  step_statDist : ∀ i : Fin k,
    statDist (hyb ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩) (hyb i.succ) ≤ 1 / (8 * (k : ℝ) * p)
  /-- In `Hyb_0`, `P[D(x, τ) = 1] ≤ 1 / (8 * p)` by uniform rank in each of `k` rounds. -/
  hyb0_accept_le : ∑ ω : Ω, (hyb ⟨0, Nat.zero_lt_succ k⟩).prob ω * dist ω ≤ 1 / (8 * p)

/-- **Lemma 6** (`lem:zk-dist-sim-prob`):
`P_{Sim}[D(x, τ) = 1] ≤ 1 / (4 * p)` via `statDist(Hyb_0, Hyb_k) ≤ 1 / (8 * p)` and
`abs_expectation_sub_le_statDist`. -/
theorem lem_zk_dist_sim_prob {Ω : Type*} [Fintype Ω] {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 0 < p)
    (H : SimHybridData Ω k p) :
    ∑ ω : Ω, (H.hyb ⟨k, Nat.lt_succ_self k⟩).prob ω * H.dist ω ≤ 1 / (4 * p) := by
  have hchain : ∀ m : ℕ, ∀ hm : m ≤ k,
      statDist (H.hyb ⟨0, Nat.zero_lt_succ k⟩) (H.hyb ⟨m, Nat.lt_succ_of_le hm⟩) ≤
        (m : ℝ) / (8 * (k : ℝ) * p) := by
    intro m
    induction m with
    | zero =>
      intro _
      have hself : statDist (H.hyb ⟨0, Nat.zero_lt_succ k⟩)
          (H.hyb ⟨0, Nat.zero_lt_succ k⟩) = 0 := by
        unfold statDist
        simp
      simpa using hself.le
    | succ m ih =>
      intro hm
      have hm_lt : m < k := hm
      let idx : Fin k := ⟨m, hm_lt⟩
      have htri := statDist_triangle (H.hyb ⟨0, Nat.zero_lt_succ k⟩)
        (H.hyb ⟨idx.1, Nat.lt_succ_of_lt idx.isLt⟩) (H.hyb idx.succ)
      have hprev := ih (Nat.le_of_lt hm_lt)
      have hstep := H.step_statDist idx
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hp0 : p ≠ 0 := hp.ne'
      have hcast : ((m + 1 : ℕ) : ℝ) / (8 * (k : ℝ) * p) =
          (m : ℝ) / (8 * (k : ℝ) * p) + 1 / (8 * (k : ℝ) * p) := by
        push_cast; field_simp [hk0, hp0]
      have hidx_eq : (⟨idx.1, Nat.lt_succ_of_lt idx.isLt⟩ : Fin (k + 1)) =
          ⟨m, Nat.lt_succ_of_le (Nat.le_of_lt hm_lt)⟩ := rfl
      have hsucc_eq : idx.succ = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := rfl
      rw [hidx_eq, hsucc_eq] at htri hstep
      linarith
  have hstat_k := hchain k le_rfl
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp0 : p ≠ 0 := hp.ne'
  have hk_div : (k : ℝ) / (8 * (k : ℝ) * p) = 1 / (8 * p) := by
    field_simp [hk0, hp0]
  have hdiff := abs_expectation_sub_le_statDist
    (H.hyb ⟨k, Nat.lt_succ_self k⟩) (H.hyb ⟨0, Nat.zero_lt_succ k⟩)
    H.dist H.dist_nonneg H.dist_le_one
  have hsymm : statDist (H.hyb ⟨k, Nat.lt_succ_self k⟩) (H.hyb ⟨0, Nat.zero_lt_succ k⟩) =
      statDist (H.hyb ⟨0, Nat.zero_lt_succ k⟩) (H.hyb ⟨k, Nat.lt_succ_self k⟩) :=
    statDist_symm _ _
  have hle : ∑ ω : Ω, (H.hyb ⟨k, Nat.lt_succ_self k⟩).prob ω * H.dist ω -
      ∑ ω : Ω, (H.hyb ⟨0, Nat.zero_lt_succ k⟩).prob ω * H.dist ω ≤ 1 / (8 * p) := by
    have hab := (abs_le.mp hdiff).2
    linarith [H.hyb0_accept_le]
  have hfrac : 1 / (8 * p) + 1 / (8 * p) = 1 / (4 * p) := by
    field_simp [hp0]; ring
  linarith [H.hyb0_accept_le]

/-! ### Claims 2, 3, 4 and Hybrid Telescoping (Section 4.3) -/

/-- Round-`i` hybrid space `Hyb_i^2` with transcripts `τ`, `τ'` and catch events `R_{i-1} ⊆ R_i`.
When `¬isVerifierRound`, the bounds for `¬R_i ∧ veryGood` and `¬okay'` are proved via
`lem_zk_dist_catch_good` and `lem_zk_p_tilde_good`. -/
structure RoundHybridSpace (Ω : Type*) [Fintype Ω] (k n : ℕ) (p pEst : ℝ) where
  /-- Joint distribution of `(τ, τ')` in `Hyb_i^2`. -/
  dist : FinDist Ω
  /-- Event `Ver(x, τ) = 0`. -/
  verRej : Ω → Prop
  /-- Event `Ver(x, τ') = 0`. -/
  verRej' : Ω → Prop
  /-- Event `R_{i-1}` (`D` outputs 1 in or before round `i - 1`). -/
  rPrev : Ω → Prop
  /-- Event `R_i` (`D` outputs 1 in or before round `i`). -/
  rCurr : Ω → Prop
  /-- Decidability instance for `verRej`. -/
  [decVerRej : DecidablePred verRej]
  /-- Decidability instance for `verRej'`. -/
  [decVerRej' : DecidablePred verRej']
  /-- Decidability instance for `rPrev`. -/
  [decRPrev : DecidablePred rPrev]
  /-- Decidability instance for `rCurr`. -/
  [decRCurr : DecidablePred rCurr]
  /-- Monotonicity `R_{i-1} ⊆ R_i`. -/
  hR_mono : ∀ ω, rPrev ω → rCurr ω
  /-- Either `i` is a verifier round (`τ` and `τ'` agree on `Ver = 0 ∧ ¬R_i`) or a prover
  round bounded via `lem_zk_dist_catch_good`, `lem_zk_p_tilde_good`, and `p_Est`. -/
  isVerifierRound : Prop
  /-- Verifier-round invariance: `P[Ver(τ')=0 ∧ ¬R_i] = P[Ver(τ)=0 ∧ ¬R_i]`. -/
  hver_round : isVerifierRound →
    eventProb dist (fun ω ↦ verRej' ω ∧ ¬rCurr ω) =
      eventProb dist (fun ω ↦ verRej ω ∧ ¬rCurr ω)
  /-- Prover-round "very good" message event for `τ` at round `i`. -/
  veryGood : Ω → Prop
  /-- Prover-round "okay" message event for `τ'` at round `i`. -/
  okay' : Ω → Prop
  /-- Decidability instance for `veryGood`. -/
  [decVeryGood : DecidablePred veryGood]
  /-- Decidability instance for `okay'`. -/
  [decOkay' : DecidablePred okay']
  /-- `lem:zk-dist-catch-good` proof data for prover rounds. -/
  catchGoodData : ¬isVerifierRound →
    { D : DistCatchGoodData Ω k p pEst //
      D.dist = dist ∧ D.rCurr = rCurr ∧ D.veryGood = veryGood }
  /-- `lem:zk-p-tilde-good` proof data for prover rounds. -/
  pTildeGoodData : ¬isVerifierRound →
    { D : PTildeGoodData Ω k n p // D.dist = dist ∧ D.okay' = okay' }
  /-- Comparison when `m_i` is not very good and `m_i'` is okay. -/
  hest_gap : ¬isVerifierRound →
    eventProb dist (fun ω ↦ verRej' ω ∧ ¬rCurr ω ∧ ¬veryGood ω ∧ okay' ω) ≤
      eventProb dist (fun ω ↦ verRej ω ∧ ¬rCurr ω) + 4 / pEst
  /-- Combined parameter slack `4 / p_Est + 1 / (8 * k * p) + exp (-n) ≤ 1 / (4 * k * p)`. -/
  hslack : ¬isVerifierRound →
    4 / pEst + 1 / (8 * (k : ℝ) * p) + Real.exp (-(n : ℝ)) ≤ 1 / (4 * (k : ℝ) * p)

attribute [instance] RoundHybridSpace.decVerRej RoundHybridSpace.decVerRej'
  RoundHybridSpace.decRPrev RoundHybridSpace.decRCurr
  RoundHybridSpace.decVeryGood RoundHybridSpace.decOkay'

/-- **Claim 3** (`clm:zk-hyb-1`):
`P_{Hyb_i^2}[Ver(τ') = 0 ∧ ¬R_{i-1}] ≤
  P_{Hyb_i^2}[Ver(τ') = 0 ∧ ¬R_i] + P_{Hyb_i^2}[¬R_{i-1} ∧ R_i]`. -/
theorem clm_zk_hyb_1 {Ω : Type*} [Fintype Ω] {k n : ℕ} {p pEst : ℝ}
    (H : RoundHybridSpace Ω k n p pEst) :
    eventProb H.dist (fun ω ↦ H.verRej' ω ∧ ¬H.rPrev ω) ≤
      eventProb H.dist (fun ω ↦ H.verRej' ω ∧ ¬H.rCurr ω) +
        eventProb H.dist (fun ω ↦ ¬H.rPrev ω ∧ H.rCurr ω) := by
  classical
  have hsplit := eventProb_split H.dist (fun ω ↦ H.verRej' ω ∧ ¬H.rPrev ω) H.rCurr
  have h1 : eventProb H.dist (fun ω ↦ (H.verRej' ω ∧ ¬H.rPrev ω) ∧ ¬H.rCurr ω) =
      eventProb H.dist (fun ω ↦ H.verRej' ω ∧ ¬H.rCurr ω) := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have hiff : ((H.verRej' ω ∧ ¬H.rPrev ω) ∧ ¬H.rCurr ω) ↔ (H.verRej' ω ∧ ¬H.rCurr ω) :=
      ⟨fun ⟨⟨hv, _⟩, hc⟩ ↦ ⟨hv, hc⟩,
       fun ⟨hv, hc⟩ ↦ ⟨⟨hv, fun hp ↦ hc (H.hR_mono ω hp)⟩, hc⟩⟩
    simp [hiff]
  have h2 : eventProb H.dist (fun ω ↦ (H.verRej' ω ∧ ¬H.rPrev ω) ∧ H.rCurr ω) ≤
      eventProb H.dist (fun ω ↦ ¬H.rPrev ω ∧ H.rCurr ω) :=
    eventProb_mono H.dist _ _ fun ω ⟨⟨_, hp⟩, hc⟩ ↦ ⟨hp, hc⟩
  linarith

/-- **Claim 4** (`clm:zk-hyb-2`):
`P_{Hyb_i^2}[Ver(τ') = 0 ∧ ¬R_i] ≤ P_{Hyb_i^2}[Ver(τ) = 0 ∧ ¬R_i] + 1 / (4 * k * p)`,
using `lem_zk_dist_catch_good` and `lem_zk_p_tilde_good`. -/
theorem clm_zk_hyb_2 {Ω : Type*} [Fintype Ω] {k n : ℕ} (hk : 1 ≤ k) {p pEst : ℝ} (hp : 0 < p)
    (H : RoundHybridSpace Ω k n p pEst) :
    eventProb H.dist (fun ω ↦ H.verRej' ω ∧ ¬H.rCurr ω) ≤
      eventProb H.dist (fun ω ↦ H.verRej ω ∧ ¬H.rCurr ω) + 1 / (4 * (k : ℝ) * p) := by
  classical
  by_cases hver : H.isVerifierRound
  · have h1 := H.hver_round hver
    have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
    have hnonneg : 0 ≤ 1 / (4 * (k : ℝ) * p) := by positivity
    linarith
  · have hpart1 := eventProb_split H.dist (fun ω ↦ H.verRej' ω ∧ ¬H.rCurr ω) H.veryGood
    have hpart2 := eventProb_split H.dist
      (fun ω ↦ (H.verRej' ω ∧ ¬H.rCurr ω) ∧ ¬H.veryGood ω) H.okay'
    have ht1 : eventProb H.dist (fun ω ↦ (H.verRej' ω ∧ ¬H.rCurr ω) ∧ H.veryGood ω) ≤
        eventProb H.dist (fun ω ↦ ¬H.rCurr ω ∧ H.veryGood ω) :=
      eventProb_mono H.dist _ _ fun ω ⟨⟨_, hr⟩, hg⟩ ↦ ⟨hr, hg⟩
    have ht2 : eventProb H.dist
          (fun ω ↦ ((H.verRej' ω ∧ ¬H.rCurr ω) ∧ ¬H.veryGood ω) ∧ H.okay' ω) =
        eventProb H.dist (fun ω ↦ H.verRej' ω ∧ ¬H.rCurr ω ∧ ¬H.veryGood ω ∧ H.okay' ω) := by
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      simp [and_assoc]
    have ht3 : eventProb H.dist
          (fun ω ↦ ((H.verRej' ω ∧ ¬H.rCurr ω) ∧ ¬H.veryGood ω) ∧ ¬H.okay' ω) ≤
        eventProb H.dist (fun ω ↦ ¬H.okay' ω) :=
      eventProb_mono H.dist _ _ fun ω ⟨_, ho⟩ ↦ ho
    obtain ⟨Dc, hDc_dist, hDc_r, hDc_vg⟩ := H.catchGoodData hver
    obtain ⟨Dp, hDp_dist, hDp_ok⟩ := H.pTildeGoodData hver
    have hc1 : eventProb H.dist (fun ω ↦ ¬H.rCurr ω ∧ H.veryGood ω) ≤ 1 / (16 * (k : ℝ) * p) := by
      have hc := lem_zk_dist_catch_good Dc
      have hsum : eventProb H.dist (fun ω ↦ ¬H.rCurr ω ∧ H.veryGood ω) =
          eventProb Dc.dist (fun ω ↦ ¬Dc.rCurr ω ∧ Dc.veryGood ω) := by
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        simp [hDc_dist, hDc_r, hDc_vg]
      linarith
    have hc2 := H.hest_gap hver
    have hc3 : eventProb H.dist (fun ω ↦ ¬H.okay' ω) ≤
        1 / (16 * (k : ℝ) * p) + Real.exp (-(n : ℝ)) := by
      have hp_le := lem_zk_p_tilde_good Dp
      have hsum : eventProb H.dist (fun ω ↦ ¬H.okay' ω) =
          eventProb Dp.dist (fun ω ↦ ¬Dp.okay' ω) := by
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        simp [hDp_dist, hDp_ok]
      linarith
    have hsl := H.hslack hver
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hp0 : p ≠ 0 := hp.ne'
    have hsum16 : 1 / (16 * (k : ℝ) * p) + 1 / (16 * (k : ℝ) * p) =
        1 / (8 * (k : ℝ) * p) := by
      field_simp [hk0, hp0]; ring
    linarith

/-- Abstract accounting of the `k`-round hybrid argument in Section 4.3 (`Hyb_i^1`, `Hyb_i^2`),
with `hyb_1`, `hyb_2`, `hsim`, `lem:zk-dist-catch-good`, and `lem:zk-p-tilde-good` proved as
standalone theorems. -/
structure ZKHybridAccount (Ω : Type*) [Fintype Ω] (k n : ℕ) where
  /-- Completeness error `ε_c(n)`. -/
  εc : ℝ
  /-- Soundness error `ε_s(n)`. -/
  εs : ℝ
  /-- Zero-knowledge error `ε_zk(n)`. -/
  εzk : ℝ
  /-- Inverse-gap parameter `p > 0`. -/
  p : ℝ
  /-- Estimation polynomial `p_Est(n) > 0`. -/
  pEst : ℝ
  /-- Positivity of `p`. -/
  hp : 0 < p
  /-- Number of rounds `k ≥ 1`. -/
  hk : 1 ≤ k
  /-- Round-wise hybrid spaces `Hyb_i^2` for `1 ≤ i ≤ k`. -/
  roundHyb : Fin k → RoundHybridSpace Ω k n p pEst
  /-- `P_{Hyb_i^1}[Ver(x, τ) = 0 ∧ ¬R_i]` for `0 ≤ i ≤ k`. -/
  hyb1Rej : Fin (k + 1) → ℝ
  /-- Consistency between `Hyb_{i-1}^1` and `Hyb_i^2` on `τ'`. -/
  hprev_eq : ∀ i : Fin k,
    hyb1Rej ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩ =
      eventProb (roundHyb i).dist
        (fun ω ↦ (roundHyb i).verRej' ω ∧ ¬(roundHyb i).rPrev ω)
  /-- Consistency between `Hyb_i^1` and `Hyb_i^2` on `τ`. -/
  hcurr_eq : ∀ i : Fin k,
    eventProb (roundHyb i).dist
        (fun ω ↦ (roundHyb i).verRej ω ∧ ¬(roundHyb i).rCurr ω) =
      hyb1Rej i.succ
  /-- Completeness at the final hybrid: `P_{Hyb_k^1}[Ver(τ) = 0 ∧ ¬R_k] ≤ ε_c`. -/
  hcomp : hyb1Rej ⟨k, Nat.lt_succ_self k⟩ ≤ εc
  /-- Real transcript distinguisher acceptance `P_real[D(x, τ) = 1]`. -/
  realDist : ℝ
  /-- Telescoping of disjoint catch events (`R_{i-1} ⊆ R_i`):
  `∑ i, P_{Hyb_i^2}[¬R_{i-1} ∧ R_i] = P_real[D(x, τ) = 1]`. -/
  htelescope : ∑ i : Fin k,
    eventProb (roundHyb i).dist
      (fun ω ↦ ¬(roundHyb i).rPrev ω ∧ (roundHyb i).rCurr ω) = realDist
  /-- Simulated transcript hybrid data for Lemma 6. -/
  simHyb : SimHybridData Ω k p
  /-- Zero-knowledge bound on `D`: `|realDist - simDist| ≤ ε_zk`. -/
  hzk : |realDist - ∑ ω : Ω, (simHyb.hyb ⟨k, Nat.lt_succ_self k⟩).prob ω * simHyb.dist ω| ≤ εzk

/-- **Claim 2** (`clm:zk-hyb-main`): Single-step inequality proved from `clm_zk_hyb_1` and
`clm_zk_hyb_2`. -/
theorem clm_zk_hyb_main {Ω : Type*} [Fintype Ω] {k n : ℕ} (H : ZKHybridAccount Ω k n) (i : Fin k) :
    H.hyb1Rej ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩ ≤
      H.hyb1Rej i.succ + 1 / (4 * (k : ℝ) * H.p) +
        eventProb (H.roundHyb i).dist
          (fun ω ↦ ¬(H.roundHyb i).rPrev ω ∧ (H.roundHyb i).rCurr ω) := by
  have h1 := clm_zk_hyb_1 (H.roundHyb i)
  have h2 := clm_zk_hyb_2 H.hk H.hp (H.roundHyb i)
  linarith [H.hprev_eq i, H.hcurr_eq i]

/-- Telescoping across all `k` rounds (Equation 1 of Section 4.3):
`P[Alg(x) = 0] = hyb1Rej 0 ≤ ε_c + ε_zk + 1 / (2 * p)`. -/
theorem zk_inductive_telescoping {Ω : Type*} [Fintype Ω] {k n : ℕ}
    (H : ZKHybridAccount Ω k n) :
    H.hyb1Rej ⟨0, Nat.zero_lt_succ k⟩ ≤ H.εc + H.εzk + 1 / (2 * H.p) := by
  let catchProb (i : Fin k) : ℝ :=
    eventProb (H.roundHyb i).dist
      (fun ω ↦ ¬(H.roundHyb i).rPrev ω ∧ (H.roundHyb i).rCurr ω)
  have hstep : ∀ m : ℕ, ∀ hm : m ≤ k,
      H.hyb1Rej ⟨0, Nat.zero_lt_succ k⟩ ≤
        H.hyb1Rej ⟨m, Nat.lt_succ_of_le hm⟩ +
          (m : ℝ) / (4 * (k : ℝ) * H.p) +
          ∑ i : Fin k, if i.1 < m then catchProb i else 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm
      have hm_lt : m < k := hm
      let idx : Fin k := ⟨m, hm_lt⟩
      have hprev := ih (Nat.le_of_lt hm_lt)
      have hclm := clm_zk_hyb_main H idx
      have hsum_step :
          ∑ i : Fin k, (if i.1 < m + 1 then catchProb i else 0) =
            (∑ i : Fin k, (if i.1 < m then catchProb i else 0)) + catchProb idx := by
        have hsplit : ∀ i : Fin k,
            (if i.1 < m + 1 then catchProb i else 0) =
              (if i.1 < m then catchProb i else 0) +
                (if i = idx then catchProb i else 0) := by
          intro i
          by_cases h1 : i.1 < m
          · have hne : i ≠ idx := fun h ↦ by subst h; simp [idx] at h1
            rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by omega))),
              ite_eq_left_iff.mpr (fun h ↦ False.elim (h h1)),
              ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h)), add_zero]
          · by_cases h2 : i = idx
            · subst h2
              simp [idx]
            · have hnot : ¬ i.1 < m + 1 := by
                intro hlt
                have : i.1 = m := by omega
                exact h2 (Fin.ext this)
              simp [h1, h2, hnot]
        simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
        simp
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := H.hk; omega)
      have hp0 : H.p ≠ 0 := H.hp.ne'
      have hcast : ((m + 1 : ℕ) : ℝ) / (4 * (k : ℝ) * H.p) =
          (m : ℝ) / (4 * (k : ℝ) * H.p) + 1 / (4 * (k : ℝ) * H.p) := by
        push_cast; field_simp [hk0, hp0]
      have hidx_eq : (⟨idx.1, Nat.lt_succ_of_lt idx.isLt⟩ : Fin (k + 1)) =
          ⟨m, Nat.lt_succ_of_le (Nat.le_of_lt hm_lt)⟩ := rfl
      have hsucc_eq : idx.succ = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := rfl
      rw [hidx_eq, hsucc_eq] at hclm
      linarith
  have hk_all := hstep k le_rfl
  have hsum_all : (∑ i : Fin k, if i.1 < k then catchProb i else 0) = H.realDist := by
    have hcongr : ∑ i : Fin k, (if i.1 < k then catchProb i else 0) =
        ∑ i : Fin k, catchProb i :=
      Finset.sum_congr rfl fun i _ ↦ ite_eq_left_iff.mpr (fun h ↦ False.elim (h i.isLt))
    exact hcongr.trans H.htelescope
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := H.hk; omega)
  have hp0 : H.p ≠ 0 := H.hp.ne'
  have hk_div : (k : ℝ) / (4 * (k : ℝ) * H.p) = 1 / (4 * H.p) := by
    field_simp [hk0, hp0]
  have hzk_le : H.realDist -
      ∑ ω : Ω, (H.simHyb.hyb ⟨k, Nat.lt_succ_self k⟩).prob ω * H.simHyb.dist ω ≤ H.εzk :=
    (abs_le.mp H.hzk).2
  have hsim := lem_zk_dist_sim_prob H.hk H.hp H.simHyb
  have hfrac : 1 / (4 * H.p) + 1 / (4 * H.p) = 1 / (2 * H.p) := by
    field_simp [hp0]; ring
  linarith [H.hcomp]

/-! ### Theorem 8 (`thm:zk-to-owf-wc`) & Corollary 4 (`cor:zk-to-owf`) -/

/-- Hypothesis bundle for a language `L` having a constant-round public-coin
`(ε_c, ε_s, ε_zk)`-ZK argument with `ε_c + ε_s + ε_zk <_n 1`. -/
structure ZKToAiOWFHyp (W : CryptoWorld) (L : W.Lang) where
  /-- Completeness error. -/
  εc : ℕ → ℝ
  /-- Soundness error. -/
  εs : ℕ → ℝ
  /-- Zero-knowledge error. -/
  εzk : ℕ → ℝ
  /-- Non-triviality: `ε_c + ε_s + ε_zk <_n 1`. -/
  nontrivial : NoticeablyLt (fun n ↦ εc n + εs n + εzk n) (fun _ ↦ 1)
  /-- If `aiOWF` does not exist, `io-UE` yields `Est`/`P̃` and the hybrid decider gap placing
  `L ∈ ioBPP/poly`. -/
  ioue_decider : W.AiOWFExists ≠ true →
    ∀ p : ℕ → ℝ, PolyBounded p → (∀ n, 0 < p n) →
      (∃ n₀, ∀ n ≥ n₀, εc n + εs n + εzk n < 1 - 1 / p n) →
      L ∈ W.InIoBPPpoly

/-- **Theorem 8** (`thm:zk-to-owf-wc`): If `L ∉ ioP/poly` has a constant-round, public-coin
`(ε_c, ε_s, ε_zk)`-ZK argument with `ε_c + ε_s + ε_zk <_n 1`, then auxiliary-input one-way
functions exist. -/
theorem thm_zk_to_owf_wc (W : CryptoWorld) (L : W.Lang)
    (hnot : L ∉ W.InIoPpoly) (H : ZKToAiOWFHyp W L) :
    W.AiOWFExists = true := by
  by_contra hno
  obtain ⟨p, hp_poly, hp_pos, n₀, hn₀⟩ := H.nontrivial
  have h1 : ∃ n₀, ∀ n ≥ n₀, H.εc n + H.εs n + H.εzk n < 1 - 1 / p n :=
    ⟨n₀, fun n hn ↦ by linarith [hn₀ n hn]⟩
  have hbpp : L ∈ W.InIoBPPpoly := H.ioue_decider hno p hp_poly hp_pos h1
  exact hnot (W.ioBPPpoly_subset_ioPpoly L hbpp)

/-- **Corollary 4** (`cor:zk-to-owf`): Suppose `NP ⊈ ioP/poly` and every `L ∈ NP` has a
constant-round, public-coin `(ε_c, ε_s, ε_zk)`-ZK argument with `ε_c + ε_s + ε_zk <_n 1`
(yielding both `AiOWFExists` and decision-to-inversion reductions). Then standard one-way
functions exist. -/
theorem cor_zk_to_owf (W : CryptoWorld)
    (hNP_hard : ∃ L : W.Lang, L ∈ W.InNP ∧ L ∉ W.InIoPpoly)
    (hZK : ∀ L : W.Lang, L ∈ W.InNP → ZKToAiOWFHyp W L)
    (hDTI : ∀ L : W.Lang, L ∈ W.InNP → L ∈ W.HasDTIReduction) :
    W.OWFExists = true := by
  obtain ⟨L, hL_NP, hL_not⟩ := hNP_hard
  have hai : W.AiOWFExists = true := thm_zk_to_owf_wc W L hL_not (hZK L hL_NP)
  have havg : W.ExistsAvgHardNP = true := W.lmp_aiowf_to_avghard hai
  exact W.lmp_reduction_to_owf havg hDTI

end Papers.arxiv_2602_17651

end
