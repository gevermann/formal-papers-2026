/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gunnar Evermann
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuwen Zhou, "A Little Advice Suffices:
   Diffie-Hellman Is as Hard as Discrete Logarithm", arXiv:2611.22290 (v1),
   https://arxiv.org/abs/2611.22290. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2611_22290.MaurerReduction

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Conditional Consequences of the Advice-Assisted DH-to-DLP Reduction

Formalization of the conditional consequences from Sections 3–6 of Yuwen Zhou,
*A Little Advice Suffices: Diffie-Hellman Is as Hard as Discrete Logarithm*
(`arXiv:2611.22290v1`, CC-BY-4.0):
- `prop_goodcurve`: Proposition (`prop:goodcurve`) — deriving a `y`-smooth genus-2
  curve over `𝔽_p` from `thm:smooth`, `thm:lpp`, and `thm:qrh` (`ZetaZeroFree (1 / 8)`).
- `prop_goodcurve_of_smooth`: combining `prop_goodcurve` with `thm_main`.
- `lem_density_of_smooth`: positive-density smooth set yields a smooth witness.
- `cor_imperfect`: failure-probability amplification `(1 - p)^k ≤ (1/3)^k` and
  expected trials `1 / p ≤ 3 / 2` for `p ≥ 2/3`.
- `thm_char_crt`: Pohlig-Hellman CRT reduction for general group order `N`, plus
  `prime_sq_dvd_le_sqrt` for `q^2 ∣ N`.
- `cor_bbf`: combining `BlackBoxField` extraction with `thm_main`.

Note: `thm:qrh` (`[OAI26]`, zero-free strip `Re s > 7/8`) is an unrefereed 2026
preprint and `thm:smooth` / `thm:lpp` are external analytic/algebraic-geometry inputs;
`thm:qrh` is parameterized as an explicit `: Prop` hypothesis `ZetaZeroFree (1 / 8)`,
and `prop_goodcurve` proves the `K > 268/11` parameter check and pigeonhole subtraction
against `thm:lpp`.
-/

namespace Papers.arxiv_2611_22290

public section

/-- `thm:qrh` (`[OAI26]`): `ζ(s) ≠ 0` for `Re s > 1 - δ` (used with `δ = 1 / 8`,
i.e. `Re s > 7 / 8`). -/
def ZetaZeroFree (δ : ℝ) : Prop :=
  ∀ s : ℂ, 1 - δ < s.re → riemannZeta s ≠ 0

/-- Lower endpoint `p² - (1/2) p^{3/2}` of the LPP short interval (`[LPP02, Thm. 1.1]`). -/
noncomputable def lppLower (p : ℕ) : ℝ :=
  (p : ℝ) ^ 2 - (1 / 2 : ℝ) * (p : ℝ) ^ ((3 : ℝ) / 2)

/-- Upper endpoint `p² + (1/2) p^{3/2}` of the LPP short interval (`[LPP02, Thm. 1.1]`). -/
noncomputable def lppUpper (p : ℕ) : ℝ :=
  (p : ℝ) ^ 2 + (1 / 2 : ℝ) * (p : ℝ) ^ ((3 : ℝ) / 2)

/-- The LPP short interval `I_p = [⌈p² - p^{3/2}/2⌉, ⌊p² + p^{3/2}/2⌋] ∩ ℕ`. -/
noncomputable def lppInterval (p : ℕ) : Finset ℕ :=
  Finset.Icc ⌈lppLower p⌉₊ ⌊lppUpper p⌋₊

/-- Smoothness bound `y(p, K) = ⌊(log(p² - p^{3/2}/2))^K⌋`. -/
noncomputable def yBound (p : ℕ) (K : ℝ) : ℕ :=
  ⌊(Real.log (lppLower p)) ^ K⌋₊

private lemma lppLower_nonneg {p : ℕ} (hp : 1 ≤ p) : 0 ≤ lppLower p := by
  have hp_real : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
  have hp_nonneg : (0 : ℝ) ≤ p := by linarith
  have hpow : (p : ℝ) ^ ((3 : ℝ) / 2) ≤ (p : ℝ) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hp_real (by norm_num)
  have hp_sq : (0 : ℝ) ≤ (p : ℝ) ^ 2 := by positivity
  rw [Real.rpow_two] at hpow
  unfold lppLower
  linarith

lemma mem_lppInterval_iff {p z : ℕ} (hp : 1 ≤ p) :
    z ∈ lppInterval p ↔ lppLower p ≤ (z : ℝ) ∧ (z : ℝ) ≤ lppUpper p := by
  have hlow : 0 ≤ lppLower p := lppLower_nonneg hp
  have hup : 0 ≤ lppUpper p := by
    unfold lppUpper
    positivity
  simp only [lppInterval, Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff hup]

lemma yBound_le_two_bitLen_pow {p : ℕ} (hp : 4 ≤ p) {K : ℝ} (hK : 0 ≤ K) :
    (yBound p K : ℝ) ≤ (2 * (bitLen p : ℝ)) ^ K := by
  have hp1 : 1 ≤ p := by omega
  have hp_real : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hlow_gt1 : 1 < lppLower p := by
    have hp_rpow : (p : ℝ) ^ ((3 : ℝ) / 2) ≤ (p : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_two] at hp_rpow
    unfold lppLower
    nlinarith
  have hlow_le : lppLower p ≤ (p : ℝ) ^ 2 := by
    unfold lppLower
    have : 0 ≤ (1 / 2 : ℝ) * (p : ℝ) ^ ((3 : ℝ) / 2) := by positivity
    linarith
  have hlog_nonneg : 0 ≤ Real.log (lppLower p) :=
    Real.log_nonneg hlow_gt1.le
  have hp_le_pow : (p : ℝ) ≤ (2 : ℝ) ^ (bitLen p) := by
    have hle : p ≤ 2 ^ bitLen p := Nat.le_pow_clog (by norm_num : 1 < 2) p
    exact_mod_cast hle
  have hlog_le : Real.log (lppLower p) ≤ 2 * (bitLen p : ℝ) := by
    calc Real.log (lppLower p)
        ≤ Real.log ((p : ℝ) ^ 2) :=
          Real.log_le_log (by linarith) hlow_le
      _ = 2 * Real.log (p : ℝ) := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * Real.log ((2 : ℝ) ^ (bitLen p)) := by gcongr
      _ = 2 * ((bitLen p : ℝ) * Real.log 2) := by rw [Real.log_pow]
      _ ≤ 2 * ((bitLen p : ℝ) * 1) := by
          gcongr
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith
      _ = 2 * (bitLen p : ℝ) := by ring
  calc (yBound p K : ℝ)
      ≤ (Real.log (lppLower p)) ^ K := by
        unfold yBound
        exact Nat.floor_le (Real.rpow_nonneg hlog_nonneg K)
    _ ≤ (2 * (bitLen p : ℝ)) ^ K :=
        Real.rpow_le_rpow hlog_nonneg hlog_le hK

/-- Smooth-number short-interval lower bound (`thm:smooth` + `[HT86]`): given
`ZetaZeroFree δ` (`δ = 1/8`), `K ≥ 25 > K*(3/4, 1/8) = 268/11`, the set of
`yBound p K`-smooth integers in `lppInterval p` has cardinality `> p`. -/
structure SmoothIntervalInput (p : ℕ) where
  /-- Smoothness exponent `K ≥ 25`. -/
  K : ℝ
  /-- `K ≥ 25` (`K₀ = 25`). -/
  hK : 25 ≤ K
  /-- Conditional on `ZetaZeroFree (1 / 8)` and `K > K*(3/4, 1/8) = 268 / 11`,
  the smooth subset `(lppInterval p).filter (IsYSmooth (yBound p K))` has cardinality `> p`. -/
  smooth_card_gt :
    ZetaZeroFree (1 / 8) →
    (13 + 30 * ((1 : ℝ) / 8)) / (((1 : ℝ) / 8) * (30 * ((3 : ℝ) / 4) - 17)) < K →
    ∀ [DecidablePred (IsYSmooth (yBound p K))],
    p < ((lppInterval p).filter (IsYSmooth (yBound p K))).card

/-- Lenstra–Pila–Pomerance (`thm:lpp`, `[LPP02, Thm. 1.1]`): for prime `p > 8100`,
all but at most `p` integers `z ∈ lppInterval p = [p² - p^{3/2}/2, p² + p^{3/2}/2] ∩ ℕ`
arise as `#J_f(𝔽_p)` (`σ.totalOrder`) for some `σ : Genus2CurveData p`. -/
structure LPPInput.{u} (p : ℕ) [Fact p.Prime] where
  /-- Exceptional integers in `lppInterval p` not realized by any `Genus2CurveData p`. -/
  exceptional : Finset ℕ
  /-- At most `p` exceptional integers. -/
  exceptional_card_le : exceptional.card ≤ p
  /-- Every non-exceptional integer in `lppInterval p` is realized by a `Genus2CurveData p`. -/
  realize : ∀ z ∈ lppInterval p, z ∉ exceptional →
    ∃ σ : Genus2CurveData.{u} p, σ.totalOrder = z

/-- **Proposition** (`prop:goodcurve`): From `thm:qrh` (`ZetaZeroFree (1 / 8)`),
`thm:smooth` (`SmoothIntervalInput p` with `K ≥ 25 > 268 / 11 = K*(3/4, 1/8)`), and
`thm:lpp` (`LPPInput p` on `lppInterval p`), there exists a `(yBound p K)`-smooth
genus-2 curve `σ : Genus2CurveData p` with `yBound p K ≤ (2 * bitLen p) ^ K`. -/
theorem prop_goodcurve.{u} {p : ℕ} [Fact p.Prime] (hp : 8100 < p)
    (h_qrh : ZetaZeroFree (1 / 8))
    (h_smooth : SmoothIntervalInput p)
    (h_lpp : LPPInput.{u} p) :
    ∃ σ : Genus2CurveData.{u} p,
      IsYSmooth (yBound p h_smooth.K) σ.totalOrder ∧
      (yBound p h_smooth.K : ℝ) ≤ (2 * (bitLen p : ℝ)) ^ h_smooth.K := by
  classical
  have hK_gt : (13 + 30 * ((1 : ℝ) / 8)) /
      (((1 : ℝ) / 8) * (30 * ((3 : ℝ) / 4) - 17)) < h_smooth.K := by
    have hconst : (13 + 30 * ((1 : ℝ) / 8)) /
        (((1 : ℝ) / 8) * (30 * ((3 : ℝ) / 4) - 17)) = 268 / 11 := by norm_num
    linarith [h_smooth.hK]
  have hcard_gt : p < ((lppInterval p).filter (IsYSmooth (yBound p h_smooth.K))).card :=
    h_smooth.smooth_card_gt h_qrh hK_gt
  have hsub : (lppInterval p).filter (IsYSmooth (yBound p h_smooth.K)) ⊆
      ((lppInterval p).filter (IsYSmooth (yBound p h_smooth.K)) \ h_lpp.exceptional) ∪
        h_lpp.exceptional := by
    intro z hz
    by_cases he : z ∈ h_lpp.exceptional
    · exact Finset.mem_union_right _ he
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, he⟩)
  have hcard_union : ((lppInterval p).filter (IsYSmooth (yBound p h_smooth.K))).card ≤
      ((lppInterval p).filter (IsYSmooth (yBound p h_smooth.K)) \ h_lpp.exceptional).card +
        h_lpp.exceptional.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hdiff_pos :
      0 < ((lppInterval p).filter (IsYSmooth (yBound p h_smooth.K)) \
        h_lpp.exceptional).card := by
    have hex := h_lpp.exceptional_card_le
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hdiff_pos
  rw [Finset.mem_sdiff, Finset.mem_filter] at hz
  obtain ⟨⟨hz_int, hz_sm⟩, hz_nexc⟩ := hz
  obtain ⟨σ, hσ⟩ := h_lpp.realize z hz_int hz_nexc
  refine ⟨σ, hσ ▸ hz_sm, yBound_le_two_bitLen_pow (by omega) (by linarith [h_smooth.hK])⟩

/-- Full `prop:goodcurve` + `thm:main` extraction: combining `prop_goodcurve` with
`thm_main` produces a `(yBound p K)`-smooth `Genus2CurveData p` together with
DH-to-DLP extraction from `target = g ^ a.val`. -/
theorem prop_goodcurve_of_smooth.{u} {p : ℕ} [Fact p.Prime] (hp : 8100 < p)
    (h_qrh : ZetaZeroFree (1 / 8))
    (h_smooth : SmoothIntervalInput p)
    (h_lpp : LPPInput.{u} p)
    {G : Type*} [Group G] [DecidableEq G] (g : G) (hg : orderOf g = p)
    (oracle : DiffieHellmanOracle G g p) :
    ∃ σ : Genus2CurveData.{u} p,
      IsYSmooth (yBound p h_smooth.K) σ.totalOrder ∧
      (yBound p h_smooth.K : ℝ) ≤ (2 * (bitLen p : ℝ)) ^ h_smooth.K ∧
      ∀ (target : G) (r a : ZMod p),
        target = g ^ a.val → IsSquare (σ.f.eval (a + r)) →
        let res := maurerExtractDH g p hg oracle σ target r
        adviceBitBudget (bitLen p) = 30 * bitLen p + 12 ∧
        res.fst = a ∧
        res.snd ≤ ∑ q ∈ σ.totalOrder.primeFactors,
          maxExp (fun i ↦ (σ.orders i).factorization q) * q ^ 4 ∧
        (150 ≤ p → p ≤ 3 * (Finset.univ.filter fun r' : ZMod p ↦
          IsSquare (σ.f.eval (a + r'))).card) := by
  obtain ⟨σ, hsmooth, hy⟩ := prop_goodcurve hp h_qrh h_smooth h_lpp
  refine ⟨σ, hsmooth, hy, fun target r a htarget hsq ↦ ?_⟩
  have hm := thm_main g p hg oracle σ target r a htarget hsq
  exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1⟩

/-- `lem:density` (pigeonhole/density extraction): if a nonempty finite set `S` of
candidates has a `δ`-fraction (`δ > 0`) of `y`-smooth elements, then at least one
element of `S` is `y`-smooth. -/
theorem lem_density_of_smooth {S : Finset ℕ} (hS : S.Nonempty) {y : ℕ}
    [DecidablePred (IsYSmooth y)] {δ : ℝ}
    (hδ : 0 < δ)
    (hdens : δ * (S.card : ℝ) ≤ ((S.filter (IsYSmooth y)).card : ℝ)) :
    ∃ n ∈ S, IsYSmooth y n := by
  have hpos_card : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hpos_filt : (0 : ℝ) < ((S.filter (IsYSmooth y)).card : ℝ) :=
    lt_of_lt_of_le (mul_pos hδ hpos_card) hdens
  have hfilt_ne : (S.filter (IsYSmooth y)).Nonempty :=
    Finset.card_pos.mp (Nat.cast_pos.mp hpos_filt)
  rcases hfilt_ne with ⟨n, hn⟩
  obtain ⟨hnS, hny⟩ := Finset.mem_filter.mp hn
  exact ⟨n, hnS, hny⟩

/-- Self-check predicate `g ^ a'.val = target` for DLP candidate `a' : ZMod p`. -/
def maurerVerify {G : Type*} [Group G] [DecidableEq G] {p : ℕ}
    (g target : G) (a' : ZMod p) : Bool :=
  decide (g ^ a'.val = target)

lemma maurerVerify_iff {G : Type*} [Group G] [DecidableEq G] {p : ℕ} [hp : Fact p.Prime]
    (g : G) (hg : orderOf g = p) (a a' : ZMod p) :
    maurerVerify g (g ^ a.val) a' = true ↔ a' = a := by
  simp only [maurerVerify, decide_eq_true_eq]
  constructor
  · intro h
    have hmod : a'.val ≡ a.val [MOD orderOf g] := pow_eq_pow_iff_modEq.mp h
    rw [hg] at hmod
    have : NeZero p := ⟨hp.out.ne_zero⟩
    have ha' : a'.val < p := ZMod.val_lt a'
    have ha : a.val < p := ZMod.val_lt a
    exact ZMod.val_injective p
      (by rwa [Nat.ModEq, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt ha] at hmod)
  · intro h; subst h; rfl

/-- Trial loop over candidate shifts `rs : List (ZMod p)`: runs `maurerExtractDH`
on each shift and returns the first candidate passing `maurerVerify g target`. -/
noncomputable def maurerAmplifyLoop {G : Type*} [Group G] [DecidableEq G]
    (g : G) (p : ℕ) [Fact p.Prime] (hg : orderOf g = p)
    (oracle : DiffieHellmanOracle G g p) (σ : Genus2CurveData p) (target : G) :
    List (ZMod p) → Option (ZMod p)
  | [] => none
  | r :: rs =>
    let a' := (maurerExtractDH g p hg oracle σ target r).fst
    if maurerVerify g target a' then some a' else maurerAmplifyLoop g p hg oracle σ target rs

/-- `cor:imperfect` (imperfect-oracle amplification, soundness/completeness of
verified shift trials, and union-bound / geometric-trial bounds):
1. Soundness: if `maurerAmplifyLoop` returns `some a'`, then `a' = a`.
2. Completeness: if any shift `r ∈ rs` makes `σ.f.eval (a + r)` a square, then
   `maurerAmplifyLoop` returns `some a`.
3. Amplification & expected-trials bound: for per-round success probability
   `q ≥ 2/3` (`q ≤ 1`) and failure probability `≤ 1/3`, `k` independent rounds
   fail with probability `(1 - q)^k ≤ (1/3)^k`, and expected trials `1 / q ≤ 3 / 2`. -/
theorem cor_imperfect {G : Type*} [Group G] [DecidableEq G]
    (g : G) (p : ℕ) [Fact p.Prime] (hg : orderOf g = p)
    (oracle : DiffieHellmanOracle G g p) (σ : Genus2CurveData p)
    (a : ZMod p) (rs : List (ZMod p))
    {q : ℝ} (hq_ge : (2 : ℝ) / 3 ≤ q) (hq_le : q ≤ 1) (k : ℕ) :
    (∀ a', maurerAmplifyLoop g p hg oracle σ (g ^ a.val) rs = some a' → a' = a) ∧
    ((∃ r ∈ rs, IsSquare (σ.f.eval (a + r))) →
      maurerAmplifyLoop g p hg oracle σ (g ^ a.val) rs = some a) ∧
    (1 - q) ^ k ≤ ((1 : ℝ) / 3) ^ k ∧ 1 / q ≤ (3 : ℝ) / 2 := by
  have hsound : ∀ l a',
      maurerAmplifyLoop g p hg oracle σ (g ^ a.val) l = some a' → a' = a := by
    intro l
    induction l with
    | nil => simp [maurerAmplifyLoop]
    | cons r tl ih =>
      intro a' h
      rw [maurerAmplifyLoop] at h
      split_ifs at h with hv
      · cases h
        exact (maurerVerify_iff g hg a _).mp hv
      · exact ih a' h
  have hcomp : (∃ r ∈ rs, IsSquare (σ.f.eval (a + r))) →
      maurerAmplifyLoop g p hg oracle σ (g ^ a.val) rs = some a := by
    induction rs with
    | nil => rintro ⟨_, hmem, _⟩; simp at hmem
    | cons r tl ih =>
      rintro ⟨r', hr', hsq'⟩
      rw [maurerAmplifyLoop]
      rcases List.mem_cons.mp hr' with rfl | htl
      · have hm := (thm_main g p hg oracle σ (g ^ a.val) r' a rfl hsq').2.1
        have hv : maurerVerify g (g ^ a.val) a = true :=
          (maurerVerify_iff g hg a a).mpr rfl
        simp only [hm, hv, ↓reduceIte]
      · split_ifs with hv
        · exact congrArg some ((maurerVerify_iff g hg a _).mp hv)
        · exact ih ⟨r', htl, hsq'⟩
  refine ⟨hsound rs, hcomp, ?_, ?_⟩
  · have hnonneg : 0 ≤ 1 - q := sub_nonneg.mpr hq_le
    have hbound : 1 - q ≤ (1 : ℝ) / 3 := by linarith
    exact pow_le_pow_left₀ hnonneg hbound k
  · have hq_pos : 0 < q := by linarith
    rw [div_le_div_iff₀ hq_pos (by norm_num : (0 : ℝ) < 2)]
    linarith

/-- For any prime `q` with `q^2 ∣ N`, we have `q ≤ Nat.sqrt N` (used in `thm:char`
to bound baby-step giant-step work on the squarefull part). -/
theorem prime_sq_dvd_le_sqrt {q N : ℕ} (hq2 : q ^ 2 ∣ N) (hN : 0 < N) :
    q ≤ Nat.sqrt N := by
  rw [Nat.le_sqrt]
  calc
    q * q = q ^ 2 := (sq q).symm
    _ ≤ N := Nat.le_of_dvd hN hq2

private lemma modEq_finset_prod_of_pairwise {x a : ℕ} (S : Finset ℕ) (f : ℕ → ℕ)
    (hcop : ∀ q ∈ S, ∀ r ∈ S, q ≠ r → Nat.Coprime (f q) (f r))
    (hmod : ∀ q ∈ S, x ≡ a [MOD f q]) :
    x ≡ a [MOD ∏ q ∈ S, f q] := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Nat.ModEq, Nat.mod_one]
  | insert q s hqs ih =>
    rw [Finset.prod_insert hqs, Nat.modEq_iff_dvd]
    have hq_mod : ((f q : ℤ) ∣ (a : ℤ) - (x : ℤ)) :=
      Nat.modEq_iff_dvd.mp (hmod q (Finset.mem_insert_self q s))
    have hs_mod : ((∏ r ∈ s, f r : ℕ) : ℤ) ∣ (a : ℤ) - (x : ℤ) :=
      Nat.modEq_iff_dvd.mp (ih
        (fun r hr t ht hne ↦ hcop r (Finset.mem_insert_of_mem hr)
          t (Finset.mem_insert_of_mem ht) hne)
        (fun r hr ↦ hmod r (Finset.mem_insert_of_mem hr)))
    have hcop_prod : Nat.Coprime (f q) (∏ r ∈ s, f r) :=
      Nat.Coprime.prod_right fun r hr ↦
        hcop q (Finset.mem_insert_self q s) r (Finset.mem_insert_of_mem hr)
          (fun h ↦ hqs (h ▸ hr))
    rw [Nat.cast_mul]
    exact (Nat.isCoprime_iff_coprime.mpr hcop_prod).mul_dvd hq_mod hs_mod

/-- `thm:char` (composite-order Pohlig-Hellman CRT reduction): if `g : G` has order
`N > 0`, and for every prime `q` dividing `N` we have an oracle finding `a mod q^e`
(where `e = N.factorization q`), then `crtList` recovers `a mod N` and hence `g^a = h`. -/
theorem thm_char_crt {G : Type*} [Group G] (g : G) (N : ℕ) (hN : 0 < N)
    (hg : orderOf g = N) (a : ℕ)
    (modOracle : ℕ → ℕ)
    (hmod : ∀ q, q.Prime → q ∣ N →
      modOracle q ≡ a [MOD q ^ (N.factorization q)]) :
    let primes := N.primeFactorsList.dedup
    let mods := primes.map fun q ↦ (q, q ^ (N.factorization q))
    let x := crtList modOracle mods
    x ≡ a [MOD N] ∧ g ^ x = g ^ a := by
  intro primes mods x
  have hmem : ∀ q ∈ primes, q.Prime ∧ q ∣ N := fun q hq ↦ by
    have hq' := List.mem_dedup.mp hq
    exact ⟨Nat.prime_of_mem_primeFactorsList hq',
      Nat.dvd_of_mem_primeFactorsList hq'⟩
  have hpairwise : mods.Pairwise fun u v ↦ Nat.Coprime u.snd v.snd := by
    rw [List.pairwise_map]
    refine (List.nodup_dedup N.primeFactorsList).pairwise_of_forall_ne
      fun q₁ hq₁ q₂ hq₂ hne ↦ ?_
    have h1 := hmem q₁ hq₁
    have h2 := hmem q₂ hq₂
    exact (Nat.coprime_primes h1.left h2.left).mpr hne |>.pow _ _
  have hpos : ∀ u ∈ mods, 0 < u.snd := fun u hu ↦ by
    rw [List.mem_map] at hu
    obtain ⟨q, hq, rfl⟩ := hu
    exact pow_pos (hmem q hq).left.pos _
  obtain ⟨_, hmod_all⟩ := crtList_spec modOracle mods hpairwise hpos
  have hmod_primes : ∀ q ∈ N.factorization.support,
      x ≡ a [MOD q ^ (N.factorization q)] := fun q hq ↦ by
    have hq_mem : q ∈ primes := by
      rw [List.mem_dedup]
      exact (Nat.mem_primeFactorsList hN.ne').mpr
        ⟨Nat.prime_of_mem_primeFactors hq, Nat.dvd_of_mem_primeFactors hq⟩
    have hu_mem : (q, q ^ (N.factorization q)) ∈ mods :=
      List.mem_map.mpr ⟨q, hq_mem, rfl⟩
    have hq_pair := hmem q hq_mem
    exact (hmod_all _ hu_mem).trans (hmod q hq_pair.left hq_pair.right)
  have hx_mod : x ≡ a [MOD N] := by
    rw [← Nat.prod_factorization_pow_eq_self hN.ne']
    refine modEq_finset_prod_of_pairwise N.factorization.support
      (fun q ↦ q ^ (N.factorization q)) ?_ hmod_primes
    intro q hq r hr hne
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hq)
      (Nat.prime_of_mem_primeFactors hr)).mpr hne |>.pow _ _
  refine ⟨hx_mod, ?_⟩
  calc
    g ^ x = g ^ (x % orderOf g) := (pow_mod_orderOf g x).symm
    _ = g ^ (a % orderOf g) := by rw [hg, hx_mod]
    _ = g ^ a := pow_mod_orderOf g a

/-- `cor:bbf` (black-box field DH-to-DLP): given any `B : BlackBoxField p Enc`,
a `Genus2CurveData p` `σ`, and an encoded challenge `target = B.encode a` with
`IsSquare (σ.f.eval (a + r))`, `maurerExtractBBF B σ target r` recovers `a`
directly in `B` (and for `dhBlackBoxField`, solves DLP in `(G, g)`). -/
theorem cor_bbf {p : ℕ} [Fact p.Prime] {Enc : Type*} [DecidableEq Enc]
    (B : BlackBoxField p Enc) (σ : Genus2CurveData p)
    (targetB : Enc) (a r : ZMod p)
    (htargetB : targetB = B.encode a) (hsq : IsSquare (σ.f.eval (a + r)))
    {G : Type*} [Group G] [DecidableEq G] (g : G) (hg : orderOf g = p)
    (oracle : DiffieHellmanOracle G g p) :
    (maurerExtractBBF B σ targetB r).fst = a ∧
    (maurerExtractBBF B σ targetB r).snd ≤
      ∑ q ∈ σ.totalOrder.primeFactors,
        maxExp (fun i ↦ (σ.orders i).factorization q) * q ^ 4 ∧
    (maurerExtractDH g p hg oracle σ (g ^ a.val) r).fst = a := by
  have hB := thm_main_bbf B σ targetB r a htargetB hsq
  have hG := thm_main g p hg oracle σ (g ^ a.val) r a rfl hsq
  exact ⟨hB.1, hB.2, hG.2.1⟩

end

end Papers.arxiv_2611_22290
