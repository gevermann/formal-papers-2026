/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2611_22290.MaurerReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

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

/-- Smooth-number short-interval lower bound (`thm:smooth` + `[HT86]`): given
`ZetaZeroFree δ`, `0 < δ ≤ 1 / 2`, `17 / 30 < θ ≤ 1`, and
`K > K*(θ, δ) = (13 + 30 * δ) / (δ * (30 * θ - 17))`, the set `S_p` of `y`-smooth
integers in the LPP interval `interval` has cardinality `> p` (in fact `> 2 * p`). -/
structure SmoothIntervalInput (p y : ℕ) (interval : Finset ℕ) where
  /-- Smoothness exponent `K ≥ 25`. -/
  K : ℝ
  /-- `K ≥ 25` (`K₀ = 25`). -/
  hK : 25 ≤ K
  /-- Conditional on `ZetaZeroFree (1 / 8)` and `K > K*(3/4, 1/8) = 268 / 11`,
  the smooth subset `interval.filter (IsYSmooth y)` has cardinality `> p`. -/
  smooth_card_gt :
    ZetaZeroFree (1 / 8) →
    (13 + 30 * ((1 : ℝ) / 8)) / (((1 : ℝ) / 8) * (30 * ((3 : ℝ) / 4) - 17)) < K →
    ∀ [DecidablePred (IsYSmooth y)],
    p < (interval.filter (IsYSmooth y)).card

/-- Lenstra–Pila–Pomerance (`thm:lpp`, `[LPP02, Thm. 1.1]`): for prime `p > 8100`,
all but at most `p` integers `z` in `interval ⊆ [p^2 - p^{3/2}/2, p^2 + p^{3/2}/2]`
arise as `#J_f(𝔽_p)` (`σ.totalOrder`) for some `σ : Genus2CurveData p`. -/
structure LPPInput.{u} (p : ℕ) [Fact p.Prime] (interval : Finset ℕ) where
  /-- Exceptional integers in `interval` not realized by any `Genus2CurveData p`. -/
  exceptional : Finset ℕ
  /-- At most `p` exceptional integers. -/
  exceptional_card_le : exceptional.card ≤ p
  /-- Every non-exceptional integer in `interval` is realized by a `Genus2CurveData p`. -/
  realize : ∀ z ∈ interval, z ∉ exceptional →
    ∃ σ : Genus2CurveData.{u} p, σ.totalOrder = z

/-- **Proposition** (`prop:goodcurve`): From `thm:qrh` (`ZetaZeroFree (1 / 8)`),
`thm:smooth` (`SmoothIntervalInput` with `K ≥ 25 > 268 / 11 = K*(3/4, 1/8)`), and
`thm:lpp` (`LPPInput`, at most `p` exceptional orders), there exists a `y`-smooth
genus-2 curve `σ : Genus2CurveData p`. -/
theorem prop_goodcurve.{u} {p y : ℕ} [Fact p.Prime] {interval : Finset ℕ}
    (h_qrh : ZetaZeroFree (1 / 8))
    (h_smooth : SmoothIntervalInput p y interval)
    (h_lpp : LPPInput.{u} p interval) :
    ∃ σ : Genus2CurveData.{u} p, IsYSmooth y σ.totalOrder := by
  classical
  have hK_gt : (13 + 30 * ((1 : ℝ) / 8)) /
      (((1 : ℝ) / 8) * (30 * ((3 : ℝ) / 4) - 17)) < h_smooth.K := by
    have hconst : (13 + 30 * ((1 : ℝ) / 8)) /
        (((1 : ℝ) / 8) * (30 * ((3 : ℝ) / 4) - 17)) = 268 / 11 := by norm_num
    linarith [h_smooth.hK]
  have hcard_gt : p < (interval.filter (IsYSmooth y)).card :=
    h_smooth.smooth_card_gt h_qrh hK_gt
  have hsub : interval.filter (IsYSmooth y) ⊆
      (interval.filter (IsYSmooth y) \ h_lpp.exceptional) ∪ h_lpp.exceptional := by
    intro z hz
    by_cases he : z ∈ h_lpp.exceptional
    · exact Finset.mem_union_right _ he
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, he⟩)
  have hcard_union : (interval.filter (IsYSmooth y)).card ≤
      (interval.filter (IsYSmooth y) \ h_lpp.exceptional).card + h_lpp.exceptional.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hdiff_pos :
      0 < (interval.filter (IsYSmooth y) \ h_lpp.exceptional).card := by
    have hex := h_lpp.exceptional_card_le
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hdiff_pos
  rw [Finset.mem_sdiff, Finset.mem_filter] at hz
  obtain ⟨⟨hz_int, hz_sm⟩, hz_nexc⟩ := hz
  obtain ⟨σ, hσ⟩ := h_lpp.realize z hz_int hz_nexc
  exact ⟨σ, hσ ▸ hz_sm⟩

/-- Full `prop:goodcurve` + `thm:main` extraction: combining `prop_goodcurve` with
`thm_main` produces a `y`-smooth `Genus2CurveData p` together with DH-to-DLP extraction. -/
theorem prop_goodcurve_of_smooth.{u} {p y : ℕ} [Fact p.Prime] {interval : Finset ℕ}
    (h_qrh : ZetaZeroFree (1 / 8))
    (h_smooth : SmoothIntervalInput p y interval)
    (h_lpp : LPPInput.{u} p interval)
    {G : Type*} [Group G] (g : G) (hg : orderOf g = p)
    (oracle : DiffieHellmanOracle G g p) :
    ∃ σ : Genus2CurveData.{u} p, IsYSmooth y σ.totalOrder ∧
      ∀ a r b : ZMod p, ∀ hb : b ^ 2 = σ.f.eval (a + r),
        let res := maurerExtract σ (σ.embed (a + r) b hb) r
        adviceBitBudget (bitLen p) = 30 * bitLen p + 12 ∧
        res.fst = a ∧
        res.snd ≤ ∑ q ∈ σ.totalOrder.primeFactors,
          maxExp (fun i ↦ (σ.orders i).factorization q) * q ^ 4 ∧
        (150 ≤ p → p ≤ 3 * (Finset.univ.filter fun r' : ZMod p ↦
          IsSquare (σ.f.eval (a + r'))).card) ∧
        (∃ bbf : BlackBoxField p G, ∀ x : ZMod p, bbf.encode x = g ^ x.val) := by
  obtain ⟨σ, hsmooth⟩ := prop_goodcurve h_qrh h_smooth h_lpp
  exact ⟨σ, hsmooth, fun a r b hb ↦ thm_main g p hg oracle σ a r b hb⟩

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

/-- `cor:imperfect` (amplification & expected-time bound): if each independent trial
succeeds with probability `p ≥ 2/3` (`p ≤ 1`), then `k` independent trials fail with
probability `(1 - p)^k ≤ (1/3)^k`, and the expected number of trials `1 / p ≤ 3 / 2`. -/
theorem cor_imperfect {p : ℝ} (hp_ge : (2 : ℝ) / 3 ≤ p) (hp_le : p ≤ 1) (k : ℕ) :
    (1 - p) ^ k ≤ ((1 : ℝ) / 3) ^ k ∧ 1 / p ≤ (3 : ℝ) / 2 := by
  refine ⟨?_, ?_⟩
  · have hnonneg : 0 ≤ 1 - p := sub_nonneg.mpr hp_le
    have hbound : 1 - p ≤ (1 : ℝ) / 3 := by linarith
    exact pow_le_pow_left₀ hnonneg hbound k
  · have hp_pos : 0 < p := by linarith
    rw [div_le_div_iff₀ hp_pos (by norm_num : (0 : ℝ) < 2)]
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

/-- `cor:bbf` (black-box field DH-to-DLP): given a `BlackBoxField p Enc`, an
element `g : G` of order `p` with a DH oracle, and a `Genus2CurveData p`, we
simultaneously get the black-box field encoding property on `Enc` and `thm_main`
extraction on `G`. -/
theorem cor_bbf {p : ℕ} [Fact p.Prime] {Enc : Type*} (B : BlackBoxField p Enc)
    {G : Type*} [Group G] (g : G) (hg : orderOf g = p)
    (oracle : DiffieHellmanOracle G g p) (σ : Genus2CurveData p)
    (a r b : ZMod p) (hb : b ^ 2 = σ.f.eval (a + r)) :
    Function.Injective B.encode ∧
    (maurerExtract σ (σ.embed (a + r) b hb) r).fst = a ∧
    (∃ bbf : BlackBoxField p G, ∀ x : ZMod p, bbf.encode x = g ^ x.val) := by
  obtain ⟨_, ha, _, _, hbbf⟩ := thm_main g p hg oracle σ a r b hb
  exact ⟨B.encode.injective, ha, hbbf⟩

end

end Papers.arxiv_2611_22290
