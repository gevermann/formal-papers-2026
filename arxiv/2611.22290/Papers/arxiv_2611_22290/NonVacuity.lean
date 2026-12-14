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

public import Papers.arxiv_2611_22290.Consequences

import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases

/-!
# Non-Vacuity Joint Witnesses

Concrete non-degenerate inhabitants demonstrating joint satisfiability of the
hypotheses of `lem_dh_bbf`, `lem_ph`, `thm_main`, `prop_goodcurve_of_smooth`,
`lem_density_of_smooth`, `cor_imperfect`, `thm_char_crt`, and `cor_bbf`:
- `witnessDH`: `DiffieHellmanOracle` on `Multiplicative (ZMod 5)` with `g = ofAdd 1`
  of exact prime order `5`.
- `witnessBasis`: `AbelianQGroupBasis` on `ZMod 4 × ZMod 2` for `q = 2`.
- `witnessCurve3`: genuine smooth genus-2 curve `y² = X⁵ + 2X⁴ + 2X² + 2` over `𝔽_3`
  with `J ≃ ZMod 7` (`orders = ![1, 1, 1, 7]`, `ξ = 2`), intertwining `0`, `+`, `-`
  with `ReducedMumford.zero`, `cantorAdd`, and `cantorNeg`.
-/

namespace Papers.arxiv_2611_22290

public section

/-- Concrete generator of `Multiplicative (ZMod 5)` of order `5`. -/
def witnessGen : Multiplicative (ZMod 5) := Multiplicative.ofAdd 1

lemma witnessGen_order : orderOf witnessGen = 5 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨?_, fun m hm hpos ↦ ?_⟩
  · rw [witnessGen, ← ofAdd_nsmul, nsmul_one, show ((5 : ℕ) : ZMod 5) = 0 by decide]
    rfl
  · change Multiplicative.ofAdd (m • (1 : ZMod 5)) = 1 → False
    intro h
    have hz : (m : ZMod 5) = 0 := by simpa using h
    have hdvd : 5 ∣ m := (ZMod.natCast_eq_zero_iff m 5).mp hz
    exact absurd (Nat.le_of_dvd hpos hdvd) (not_le_of_gt hm)

/-- Concrete non-degenerate `DiffieHellmanOracle` on `Multiplicative (ZMod 5)`. -/
def witnessDH : DiffieHellmanOracle (Multiplicative (ZMod 5)) witnessGen 5 where
  dh h₁ h₂ := Multiplicative.ofAdd (Multiplicative.toAdd h₁ * Multiplicative.toAdd h₂)
  dh_pow a b := by
    rw [witnessGen, ← ofAdd_nsmul, ← ofAdd_nsmul, ← ofAdd_nsmul]
    simp only [toAdd_ofAdd, nsmul_eq_mul, mul_one, ← Nat.cast_mul]

/-- Concrete `AbelianQGroupBasis` on `ZMod 4 × ZMod 2` (`q = 2`, exponents `[2, 1]`). -/
def witnessBasis : AbelianQGroupBasis (ZMod 4 × ZMod 2) 2 2 ![2, 1] where
  q_prime := Nat.prime_two
  basis := ![(1, 0), (0, 1)]
  order_basis i := by
    match i with
    | 0 =>
      rw [addOrderOf_eq_iff (by norm_num)]
      refine ⟨by decide, fun m hm hpos hm0 ↦ ?_⟩
      change m < 2 ^ 2 at hm
      have hcases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hcases with rfl | rfl | rfl <;> revert hm0 <;> decide
    | 1 =>
      rw [addOrderOf_eq_iff (by norm_num)]
      refine ⟨by decide, fun m hm hpos hm0 ↦ ?_⟩
      change m < 2 ^ 1 at hm
      have hcases : m = 1 := by omega
      subst hcases
      revert hm0
      decide
  unique_repr x := by
    rcases x with ⟨x₀, x₁⟩
    refine ⟨![x₀.val, x₁.val],
      ⟨fun i ↦ by fin_cases i <;> [exact ZMod.val_lt x₀; exact ZMod.val_lt x₁], ?_⟩, ?_⟩
    · ext <;> simp [Fin.sum_univ_two]
    · intro k ⟨hk_lt, hk_eq⟩
      funext i
      match i with
      | 0 =>
        have h0 : x₀ = (k 0 : ZMod 4) := by
          have := congrArg Prod.fst hk_eq
          simpa [Fin.sum_univ_two] using this
        have hlt : k 0 < 4 := by simpa using hk_lt 0
        rw [← ZMod.val_natCast_of_lt hlt, ← h0]
        rfl
      | 1 =>
        have h1 : x₁ = (k 1 : ZMod 2) := by
          have := congrArg Prod.snd hk_eq
          simpa [Fin.sum_univ_two] using this
        have hlt : k 1 < 2 := by simpa using hk_lt 1
        rw [← ZMod.val_natCast_of_lt hlt, ← h1]
        rfl

private lemma witness_nonsquare_two_mod3 : ¬IsSquare (2 : ZMod 3) := by
  rintro ⟨x, hx⟩
  fin_cases x <;> contradiction

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Concrete generator of `Multiplicative (ZMod 3)` of order `3`. -/
def witnessGen3 : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1

lemma witnessGen3_order : orderOf witnessGen3 = 3 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨?_, fun m hm hpos ↦ ?_⟩
  · rw [witnessGen3, ← ofAdd_nsmul, nsmul_one, show ((3 : ℕ) : ZMod 3) = 0 by decide]
    rfl
  · change Multiplicative.ofAdd (m • (1 : ZMod 3)) = 1 → False
    intro h
    have hz : (m : ZMod 3) = 0 := by simpa using h
    have hdvd : 3 ∣ m := (ZMod.natCast_eq_zero_iff m 3).mp hz
    exact absurd (Nat.le_of_dvd hpos hdvd) (not_le_of_gt hm)

/-- Concrete non-degenerate `DiffieHellmanOracle` on `Multiplicative (ZMod 3)`. -/
def witnessDH3 : DiffieHellmanOracle (Multiplicative (ZMod 3)) witnessGen3 3 where
  dh h₁ h₂ := Multiplicative.ofAdd (Multiplicative.toAdd h₁ * Multiplicative.toAdd h₂)
  dh_pow a b := by
    rw [witnessGen3, ← ofAdd_nsmul, ← ofAdd_nsmul, ← ofAdd_nsmul]
    simp only [toAdd_ofAdd, nsmul_eq_mul, mul_one, ← Nat.cast_mul]

/-- Identity black-box field on `ZMod 3` (computable, for `decide` verification). -/
private def idBBF3 : BlackBoxField 3 (ZMod 3) where
  encode := Function.Embedding.refl (ZMod 3)
  zeroEnc := 0
  oneEnc := 1
  addOp := (· + ·)
  subOp := (· - ·)
  mulOp := (· * ·)
  invOp := fun x ↦ if x == 2 then 2 else x
  zero_spec := rfl
  one_spec := rfl
  add_spec _ _ := rfl
  sub_spec _ _ := rfl
  mul_spec _ _ := rfl
  inv_spec a ha := by
    fin_cases a
    · exact absurd rfl ha
    · change (if (1 : ZMod 3) == 2 then 2 else 1) = (1 : ZMod 3)⁻¹
      rw [inv_one]; decide
    · change (if (2 : ZMod 3) == 2 then 2 else 2) = (2 : ZMod 3)⁻¹
      rw [show (2 : ZMod 3)⁻¹ = 2 from inv_eq_of_mul_eq_one_right (by decide)]
      decide

private noncomputable def witnessF3 : Polynomial (ZMod 3) :=
  listToPoly [2, 0, 2, 0, 2, 1]

private lemma witnessF3_eq :
    witnessF3 = Polynomial.C 2 + Polynomial.C 2 * Polynomial.X ^ 2 +
      Polynomial.C 2 * Polynomial.X ^ 4 + Polynomial.X ^ 5 := by
  simp only [witnessF3, listToPoly_cons, listToPoly_nil, mul_zero, add_zero,
    Polynomial.C_0, zero_add, Polynomial.C_1, mul_one]
  ring

private lemma witnessF3_deg : witnessF3.natDegree = 5 := by
  rw [witnessF3_eq]
  compute_degree!

private lemma witnessF3_monic : witnessF3.Monic := by
  rw [witnessF3_eq]
  have hdeg : (Polynomial.C 2 + Polynomial.C 2 * Polynomial.X ^ 2 +
      Polynomial.C (2 : ZMod 3) * Polynomial.X ^ 4).degree <
      (Polynomial.X ^ 5 : Polynomial (ZMod 3)).degree := by
    compute_degree!
  exact (Polynomial.monic_X_pow 5).add_of_right hdeg

private lemma witnessF3_sqfree : Squarefree witnessF3 := by
  refine Polynomial.Separable.squarefree ?_
  rw [Polynomial.Separable]
  have hderiv : Polynomial.derivative witnessF3 = listToPoly [0, 1, 0, 2, 2] := by
    rw [witnessF3_eq]
    simp only [Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_mul,
      Polynomial.derivative_X_pow, zero_mul, zero_add]
    have hrhs : listToPoly ([0, 1, 0, 2, 2] : List (ZMod 3)) =
        Polynomial.X + Polynomial.C 2 * Polynomial.X ^ 3 + Polynomial.C 2 * Polynomial.X ^ 4 := by
      simp [listToPoly_cons, listToPoly_nil]; ring
    rw [hrhs]
    ext i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ 5 ≤ i by omega) with
      rfl | rfl | rfl | rfl | rfl | hi
    · simp
    · simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, AddMonoidAlgebra.coeff_add,
        Finsupp.coe_add, Pi.add_apply, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X,
        Polynomial.coeff_C_zero, Polynomial.coeff_X_pow, OfNat.one_ne_ofNat, ↓reduceIte,
        mul_zero, add_zero, Polynomial.coeff_X_one]
      decide
    · simp [Polynomial.coeff_X]
    · simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, AddMonoidAlgebra.coeff_add,
        Finsupp.coe_add, Pi.add_apply, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X,
        Polynomial.coeff_C_succ, mul_zero, Polynomial.coeff_X_pow, ↓reduceIte, mul_one,
        zero_add, Nat.reduceEqDiff, add_zero]
      rw [Polynomial.coeff_X_of_ne_one (by decide : (3 : ℕ) ≠ 1)]
      decide
    · simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, AddMonoidAlgebra.coeff_add,
        Finsupp.coe_add, Pi.add_apply, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X,
        Polynomial.coeff_C_succ, mul_zero, Polynomial.coeff_X_pow, Nat.succ_ne_self,
        ↓reduceIte, add_zero, mul_one, zero_add]
      rw [Polynomial.coeff_X_of_ne_one (by decide : (4 : ℕ) ≠ 1)]
      decide
    · simp [Polynomial.coeff_X, Polynomial.coeff_X_pow, show (1 : ℕ) ≠ i by omega,
        show i ≠ 3 by omega, show i ≠ 4 by omega]
  have hbez_list :
      polyOpsAdd (zmodFieldOps 3)
        (polyOpsMul (zmodFieldOps 3) [2, 0, 1, 2] [2, 0, 2, 0, 2, 1])
        (polyOpsMul (zmodFieldOps 3) [0, 0, 2, 0, 2] [0, 1, 0, 2, 2]) = [1] := by
    decide
  have hbez := congrArg listToPoly hbez_list
  rw [eq_polyToList_of_trim [2, 0, 1, 2] (by decide),
    eq_polyToList_of_trim [2, 0, 2, 0, 2, 1] (by decide),
    eq_polyToList_of_trim [0, 0, 2, 0, 2] (by decide),
    eq_polyToList_of_trim [0, 1, 0, 2, 2] (by decide),
    polyOpsMul_eq, polyOpsMul_eq, polyOpsAdd_eq, listToPoly_polyToList] at hbez
  have h1 : listToPoly ([1] : List (ZMod 3)) = 1 := by
    simp [listToPoly_cons, listToPoly_nil]
  rw [h1] at hbez
  refine ⟨listToPoly [2, 0, 1, 2], listToPoly [0, 0, 2, 0, 2], ?_⟩
  change listToPoly [2, 0, 1, 2] * listToPoly [2, 0, 2, 0, 2, 1] +
    listToPoly [0, 0, 2, 0, 2] * Polynomial.derivative witnessF3 = 1
  rw [hderiv]
  exact hbez

private def dEnc3 : Fin 7 → EncodedMumford (ZMod 3)
  | 0 => ([1], [])
  | 1 => ([2, 1], [1])
  | 2 => ([1, 1, 1], [0, 1])
  | 3 => ([2, 1, 1], [1, 2])
  | 4 => ([2, 1, 1], [2, 1])
  | 5 => ([1, 1, 1], [0, 2])
  | 6 => ([2, 1], [2])

private lemma monic_deg2 (a b : ZMod 3) : (listToPoly [a, b, 1]).Monic := by
  have heq : listToPoly [a, b, 1] =
      Polynomial.X ^ 2 + (Polynomial.C a + Polynomial.C b * Polynomial.X) := by
    simp [listToPoly_cons, listToPoly_nil]; ring
  rw [heq]
  have hdeg : (Polynomial.C a + Polynomial.C b * Polynomial.X).degree <
      (Polynomial.X ^ 2 : Polynomial (ZMod 3)).degree := by
    compute_degree!
  exact (Polynomial.monic_X_pow 2).add_of_left hdeg

private lemma list_dvd_f_sub (u v q : List (ZMod 3))
    (hu : trimList 0 u = u) (hv : trimList 0 v = v) (hq : trimList 0 q = q)
    (hl : polyOpsSub (zmodFieldOps 3) [2, 0, 2, 0, 2, 1]
        (polyOpsMul (zmodFieldOps 3) v v) = polyOpsMul (zmodFieldOps 3) u q) :
    listToPoly u ∣ listToPoly v ^ 2 - witnessF3 := by
  refine ⟨-listToPoly q, ?_⟩
  have hp := congrArg listToPoly hl
  have hf : [2, 0, 2, 0, 2, 1] = polyToList witnessF3 := by
    rw [witnessF3, ← eq_polyToList_of_trim _ (by decide)]
  rw [hf, eq_polyToList_of_trim u hu, eq_polyToList_of_trim v hv,
    eq_polyToList_of_trim q hq, polyOpsMul_eq, polyOpsMul_eq, ← sq, polyOpsSub_eq,
    listToPoly_polyToList, listToPoly_polyToList] at hp
  linear_combination -hp

private noncomputable def dPolys3 : Fin 7 → ReducedMumford (ZMod 3) witnessF3
  | 0 => ReducedMumford.zero witnessF3
  | 1 =>
    { u := listToPoly [2, 1]
      v := listToPoly [1]
      u_monic := by
        rw [show listToPoly ([2, 1] : List (ZMod 3)) = Polynomial.X + Polynomial.C 2 by
          simp [listToPoly_cons, listToPoly_nil]; ring]
        exact Polynomial.monic_X_add_C 2
      u_deg := by
        simp only [listToPoly_cons, listToPoly_nil, mul_zero, add_zero, Polynomial.C_1, mul_one]
        compute_degree!
      v_deg := by
        have h1 : (listToPoly ([1] : List (ZMod 3))).degree = 0 := by
          simp only [listToPoly_cons, listToPoly_nil, mul_zero, add_zero, Polynomial.C_1]
          compute_degree!
        have h2 : (listToPoly ([2, 1] : List (ZMod 3))).degree = 1 := by
          simp only [listToPoly_cons, listToPoly_nil, mul_zero, add_zero, Polynomial.C_1, mul_one]
          compute_degree!
        rw [h1, h2]; decide
      dvd := list_dvd_f_sub _ _ [2, 2, 0, 0, 1] (by decide) (by decide) (by decide) (by decide) }
  | 2 =>
    { u := listToPoly [1, 1, 1]
      v := listToPoly [0, 1]
      u_monic := monic_deg2 1 1
      u_deg := by
        simp only [listToPoly_cons, listToPoly_nil, mul_zero, add_zero, Polynomial.C_1, mul_one]
        compute_degree!
      v_deg := by
        have h1 : (listToPoly ([0, 1] : List (ZMod 3))).degree = 1 := by
          simp only [listToPoly_cons, listToPoly_nil, mul_zero, add_zero, Polynomial.C_0, zero_add,
            Polynomial.C_1, mul_one]
          compute_degree!
        have h2 : (listToPoly ([1, 1, 1] : List (ZMod 3))).degree = 2 := by
          simp only [listToPoly_cons, listToPoly_nil, mul_zero, add_zero, Polynomial.C_1, mul_one]
          compute_degree!
        rw [h1, h2]; decide
      dvd := list_dvd_f_sub _ _ [2, 1, 1, 1] (by decide) (by decide) (by decide) (by decide) }
  | 3 =>
    { u := listToPoly [2, 1, 1]
      v := listToPoly [1, 2]
      u_monic := monic_deg2 2 1
      u_deg := by
        simp only [listToPoly_cons, listToPoly_nil, mul_zero, add_zero, Polynomial.C_1, mul_one]
        compute_degree!
      v_deg := by
        have h1 : (listToPoly ([1, 2] : List (ZMod 3))).degree = 1 := by
          simp only [listToPoly_cons, listToPoly_nil, mul_zero, add_zero, Polynomial.C_1]
          compute_degree!
        have h2 : (listToPoly ([2, 1, 1] : List (ZMod 3))).degree = 2 := by
          simp only [listToPoly_cons, listToPoly_nil, mul_zero, add_zero, Polynomial.C_1, mul_one]
          compute_degree!
        rw [h1, h2]; decide
      dvd := list_dvd_f_sub _ _ [2, 0, 1, 1] (by decide) (by decide) (by decide) (by decide) }
  | 4 =>
    { u := listToPoly [2, 1, 1]
      v := listToPoly [2, 1]
      u_monic := monic_deg2 2 1
      u_deg := by
        simp only [listToPoly_cons, listToPoly_nil, mul_zero, add_zero, Polynomial.C_1, mul_one]
        compute_degree!
      v_deg := by
        have h1 : (listToPoly ([2, 1] : List (ZMod 3))).degree = 1 := by
          simp only [listToPoly_cons, listToPoly_nil, mul_zero, add_zero, Polynomial.C_1, mul_one]
          compute_degree!
        have h2 : (listToPoly ([2, 1, 1] : List (ZMod 3))).degree = 2 := by
          simp only [listToPoly_cons, listToPoly_nil, mul_zero, add_zero, Polynomial.C_1, mul_one]
          compute_degree!
        rw [h1, h2]; decide
      dvd := list_dvd_f_sub _ _ [2, 0, 1, 1] (by decide) (by decide) (by decide) (by decide) }
  | 5 =>
    { u := listToPoly [1, 1, 1]
      v := listToPoly [0, 2]
      u_monic := monic_deg2 1 1
      u_deg := by
        simp only [listToPoly_cons, listToPoly_nil, mul_zero, add_zero, Polynomial.C_1, mul_one]
        compute_degree!
      v_deg := by
        have h1 : (listToPoly ([0, 2] : List (ZMod 3))).degree = 1 := by
          simp only [listToPoly_cons, listToPoly_nil, mul_zero, add_zero, Polynomial.C_0, zero_add]
          compute_degree!
        have h2 : (listToPoly ([1, 1, 1] : List (ZMod 3))).degree = 2 := by
          simp only [listToPoly_cons, listToPoly_nil, mul_zero, add_zero, Polynomial.C_1, mul_one]
          compute_degree!
        rw [h1, h2]; decide
      dvd := list_dvd_f_sub _ _ [2, 1, 1, 1] (by decide) (by decide) (by decide) (by decide) }
  | 6 =>
    { u := listToPoly [2, 1]
      v := listToPoly [2]
      u_monic := by
        rw [show listToPoly ([2, 1] : List (ZMod 3)) = Polynomial.X + Polynomial.C 2 by
          simp [listToPoly_cons, listToPoly_nil]; ring]
        exact Polynomial.monic_X_add_C 2
      u_deg := by
        simp only [listToPoly_cons, listToPoly_nil, mul_zero, add_zero, Polynomial.C_1, mul_one]
        compute_degree!
      v_deg := by
        have h1 : (listToPoly ([2] : List (ZMod 3))).degree = 0 := by
          simp only [listToPoly_cons, listToPoly_nil, mul_zero, add_zero]
          compute_degree!
        have h2 : (listToPoly ([2, 1] : List (ZMod 3))).degree = 1 := by
          simp only [listToPoly_cons, listToPoly_nil, mul_zero, add_zero, Polynomial.C_1, mul_one]
          compute_degree!
        rw [h1, h2]; decide
      dvd := list_dvd_f_sub _ _ [2, 2, 0, 0, 1] (by decide) (by decide) (by decide) (by decide) }

private lemma encodeMumford_dPolys3 (k : Fin 7) :
    encodeMumford idBBF3 (dPolys3 k) = dEnc3 k := by
  have henc : ∀ l : List (ZMod 3), trimList 0 l = l →
      encodePoly idBBF3 (listToPoly l) = l := by
    intro l hl
    rw [encodePoly_eq, ← eq_polyToList_of_trim l hl]
    exact List.map_id l
  fin_cases k
  · simp only [dPolys3, dEnc3, encodeMumford, encodePoly_eq, ReducedMumford.zero_u,
      ReducedMumford.zero_v, (polyToList_eq_nil_iff (0 : Polynomial (ZMod 3))).mpr rfl]
    rw [← Polynomial.C_1, polyToList_C_ne_zero (one_ne_zero : (1 : ZMod 3) ≠ 0)]
    exact Prod.ext (List.map_id _) (List.map_id _)
  · simp only [dPolys3, dEnc3, encodeMumford]
    rw [henc _ (by decide), henc _ (by decide)]
  · simp only [dPolys3, dEnc3, encodeMumford]
    rw [henc _ (by decide), henc _ (by decide)]
  · simp only [dPolys3, dEnc3, encodeMumford]
    rw [henc _ (by decide), henc _ (by decide)]
  · simp only [dPolys3, dEnc3, encodeMumford]
    rw [henc _ (by decide), henc _ (by decide)]
  · simp only [dPolys3, dEnc3, encodeMumford]
    rw [henc _ (by decide), henc _ (by decide)]
  · simp only [dPolys3, dEnc3, encodeMumford]
    rw [henc _ (by decide), henc _ (by decide)]

private lemma dEnc3_inj : Function.Injective dEnc3 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

private lemma dEnc3_add (i j : Fin 7) :
    bbfCantorAdd idBBF3 [2, 0, 2, 0, 2, 1] (dEnc3 i) (dEnc3 j) = dEnc3 (i + j) := by
  fin_cases i <;> fin_cases j <;> decide

private lemma dEnc3_neg (i : Fin 7) :
    bbfCantorNeg idBBF3 (dEnc3 i) = dEnc3 (-i) := by
  fin_cases i <;> decide

private def isGoodDeg2 (u₀ u₁ v₀ v₁ : ZMod 3) : Bool :=
  (polyOpsDivMod (bbfFieldOps idBBF3)
    (polyOpsSub (bbfFieldOps idBBF3) [2, 0, 2, 0, 2, 1]
      (polyOpsMul (bbfFieldOps idBBF3)
        (polyOpsTrim (bbfFieldOps idBBF3) [v₀, v₁])
        (polyOpsTrim (bbfFieldOps idBBF3) [v₀, v₁])))
    [u₀, u₁, 1]).2 == []

private def zmod3List : List (ZMod 3) := [0, 1, 2]

private lemma mem_zmod3List (x : ZMod 3) : x ∈ zmod3List := by
  fin_cases x
  · left
  · right; left
  · right; right; left

private def checkAllDeg2 : Bool :=
  zmod3List.all fun u₀ ↦
    zmod3List.all fun u₁ ↦
      zmod3List.all fun v₀ ↦
        zmod3List.all fun v₁ ↦
          !isGoodDeg2 u₀ u₁ v₀ v₁ ||
            (([u₀, u₁, 1], polyOpsTrim (bbfFieldOps idBBF3) [v₀, v₁]) ∈
              [dEnc3 2, dEnc3 3, dEnc3 4, dEnc3 5])

private lemma checkAllDeg2_true : checkAllDeg2 = true := by decide

private lemma goodDeg2_mem (u₀ u₁ v₀ v₁ : ZMod 3)
    (h : isGoodDeg2 u₀ u₁ v₀ v₁ = true) :
    ([u₀, u₁, 1], polyOpsTrim (bbfFieldOps idBBF3) [v₀, v₁]) ∈
      [dEnc3 2, dEnc3 3, dEnc3 4, dEnc3 5] := by
  have hall := checkAllDeg2_true
  simp only [checkAllDeg2, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hall
  have h0 := hall u₀ (mem_zmod3List u₀) u₁ (mem_zmod3List u₁)
    v₀ (mem_zmod3List v₀) v₁ (mem_zmod3List v₁)
  simp only [h, Bool.true_eq_false, false_or, decide_eq_true_eq] at h0
  exact h0

private lemma goodDeg1_cases (u₀ v₀ : ZMod 3)
    (h : (2 + 2 * (-u₀) ^ 2 + 2 * (-u₀) ^ 4 + (-u₀) ^ 5) - v₀ ^ 2 = 0) :
    (u₀, v₀) = (2, 1) ∨ (u₀, v₀) = (2, 2) := by
  revert h
  fin_cases u₀ <;> fin_cases v₀ <;> decide

private lemma trim_deg2 (u₀ u₁ : ZMod 3) : trimList 0 [u₀, u₁, 1] = [u₀, u₁, 1] := by
  fin_cases u₀ <;> fin_cases u₁ <;> decide

private lemma dPolys3_surj (D : ReducedMumford (ZMod 3) witnessF3) :
    ∃ k : Fin 7, D = dPolys3 k := by
  have hdeg := D.u_deg
  have hlt2 : D.u.natDegree = 0 ∨ D.u.natDegree = 1 ∨ D.u.natDegree = 2 := by omega
  rcases hlt2 with h0 | h1 | h2
  · refine ⟨0, ?_⟩
    have hu1 : D.u = 1 := Polynomial.eq_one_of_monic_natDegree_zero D.u_monic h0
    have hv0 : D.v = 0 := by
      have hvd := D.v_deg
      rw [hu1, Polynomial.degree_one] at hvd
      by_contra hv0
      exact absurd hvd (not_lt_of_ge (Polynomial.zero_le_degree_iff.mpr hv0))
    apply encodeMumford_injective idBBF3
    simp [encodeMumford, encodePoly_eq, hu1, hv0, dPolys3,
      ReducedMumford.zero_u, ReducedMumford.zero_v]
  · have hu : D.u = Polynomial.X + Polynomial.C (D.u.coeff 0) := by
      ext i
      rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with rfl | rfl | hi
      · simp
      · have hlc := D.u_monic.leadingCoeff
        rw [Polynomial.leadingCoeff, h1] at hlc
        simp [hlc]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : D.u.natDegree < i)]
        simp [Polynomial.coeff_X, Polynomial.coeff_C, show i ≠ 0 by omega,
          show (1 : ℕ) ≠ i by omega]
    have hv : D.v = Polynomial.C (D.v.coeff 0) := by
      have hvd : D.v.degree < 1 := by
        have := D.v_deg
        rwa [Polynomial.degree_eq_natDegree D.u_monic.ne_zero, h1] at this
      have hnat : D.v.natDegree = 0 := by
        by_contra hne
        have hv0 : D.v ≠ 0 := fun h0 ↦ by simp [h0] at hne
        rw [Polynomial.degree_eq_natDegree hv0] at hvd
        exact absurd hvd (by exact_mod_cast (by omega : ¬D.v.natDegree < 1))
      exact Polynomial.eq_C_of_natDegree_eq_zero hnat
    have hdvd : D.u ∣ witnessF3 - D.v ^ 2 := by
      obtain ⟨q, hq⟩ := D.dvd
      exact ⟨-q, by linear_combination -hq⟩
    rw [hu, hv] at hdvd
    have heval : (witnessF3 - (Polynomial.C (D.v.coeff 0)) ^ 2).eval (-(D.u.coeff 0)) = 0 := by
      obtain ⟨q, hq⟩ := hdvd
      rw [hq, Polynomial.eval_mul]
      simp
    have hmem : (D.u.coeff 0, D.v.coeff 0) = (2, 1) ∨
        (D.u.coeff 0, D.v.coeff 0) = (2, 2) := by
      apply goodDeg1_cases
      simpa [witnessF3_eq] using heval
    rcases hmem with hpair | hpair
    · refine ⟨1, encodeMumford_injective idBBF3 ?_⟩
      rw [encodeMumford_dPolys3 1]
      have hu_eq : D.u = listToPoly [2, 1] := by
        rw [hu, show D.u.coeff 0 = 2 from congrArg Prod.fst hpair]
        simp [listToPoly_cons, listToPoly_nil]; ring
      have hv_eq : D.v = listToPoly [1] := by
        rw [hv, show D.v.coeff 0 = 1 from congrArg Prod.snd hpair]
        simp [listToPoly_cons, listToPoly_nil]
      have hd1 := encodeMumford_dPolys3 1
      simpa [dPolys3, dEnc3, encodeMumford, hu_eq, hv_eq] using hd1
    · refine ⟨6, encodeMumford_injective idBBF3 ?_⟩
      rw [encodeMumford_dPolys3 6]
      have hu_eq : D.u = listToPoly [2, 1] := by
        rw [hu, show D.u.coeff 0 = 2 from congrArg Prod.fst hpair]
        simp [listToPoly_cons, listToPoly_nil]; ring
      have hv_eq : D.v = listToPoly [2] := by
        rw [hv, show D.v.coeff 0 = 2 from congrArg Prod.snd hpair]
        simp [listToPoly_cons, listToPoly_nil]
      have hd6 := encodeMumford_dPolys3 6
      simpa [dPolys3, dEnc3, encodeMumford, hu_eq, hv_eq] using hd6
  · have hu : D.u = listToPoly [D.u.coeff 0, D.u.coeff 1, 1] := by
      ext i
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with rfl | rfl | rfl | hi
      · simp
      · simp
      · have hlc := D.u_monic.leadingCoeff
        rw [Polynomial.leadingCoeff, h2] at hlc
        simp [hlc]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : D.u.natDegree < i),
          listToPoly_coeff, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by simp; omega)]
        rfl
    have hv : D.v = listToPoly [D.v.coeff 0, D.v.coeff 1] := by
      have hvd : D.v.degree < 2 := by
        have := D.v_deg
        rwa [Polynomial.degree_eq_natDegree D.u_monic.ne_zero, h2] at this
      have hnat : D.v.natDegree < 2 := by
        by_cases hv0 : D.v = 0
        · simp [hv0]
        · rw [Polynomial.degree_eq_natDegree hv0] at hvd
          exact_mod_cast hvd
      ext i
      rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with rfl | rfl | hi
      · simp
      · simp
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : D.v.natDegree < i)]
        simp [Polynomial.coeff_C, Polynomial.coeff_X, show i ≠ 0 by omega,
          show (1 : ℕ) ≠ i by omega]
    have hrem0 : (witnessF3 - D.v ^ 2) % D.u = 0 := by
      apply EuclideanDomain.mod_eq_zero.mpr
      obtain ⟨q, hq⟩ := D.dvd
      exact ⟨-q, by linear_combination -hq⟩
    have hid_trim : ∀ l : List (ZMod 3),
        polyOpsTrim (bbfFieldOps idBBF3) l = polyOpsTrim (zmodFieldOps 3) l := fun l ↦ by
      have h := polyOpsTrim_map idBBF3 l
      rwa [show (⇑idBBF3.encode : ZMod 3 → ZMod 3) = id from rfl,
        List.map_id, List.map_id] at h
    have hid_mul : ∀ xs ys : List (ZMod 3),
        polyOpsMul (bbfFieldOps idBBF3) xs ys = polyOpsMul (zmodFieldOps 3) xs ys := fun xs ys ↦ by
      have h := polyOpsMul_map idBBF3 xs ys
      rwa [show (⇑idBBF3.encode : ZMod 3 → ZMod 3) = id from rfl,
        List.map_id, List.map_id, List.map_id] at h
    have hid_sub : ∀ xs ys : List (ZMod 3),
        polyOpsSub (bbfFieldOps idBBF3) xs ys = polyOpsSub (zmodFieldOps 3) xs ys := fun xs ys ↦ by
      have h := polyOpsSub_map idBBF3 xs ys
      rwa [show (⇑idBBF3.encode : ZMod 3 → ZMod 3) = id from rfl,
        List.map_id, List.map_id, List.map_id] at h
    have hid_divMod : ∀ xs ys : List (ZMod 3), ys.getLast? ≠ some 0 →
        polyOpsDivMod (bbfFieldOps idBBF3) xs ys =
          polyOpsDivMod (zmodFieldOps 3) xs ys := fun xs ys hlast ↦ by
      have h := polyOpsDivMod_map idBBF3 xs ys hlast
      dsimp only [] at h
      rwa [show (⇑idBBF3.encode : ZMod 3 → ZMod 3) = id from rfl,
        List.map_id, List.map_id, List.map_id, List.map_id] at h
    have hgood : isGoodDeg2 (D.u.coeff 0) (D.u.coeff 1) (D.v.coeff 0) (D.v.coeff 1) = true := by
      dsimp only [isGoodDeg2]
      rw [beq_iff_eq]
      have hf_list : [2, 0, 2, 0, 2, 1] = polyToList witnessF3 := by
        rw [witnessF3, ← eq_polyToList_of_trim _ (by decide)]
      have hu_list : [D.u.coeff 0, D.u.coeff 1, 1] = polyToList D.u := by
        conv_rhs => rw [hu]
        exact eq_polyToList_of_trim _ (trim_deg2 _ _)
      have hv_list : polyOpsTrim (bbfFieldOps idBBF3) [D.v.coeff 0, D.v.coeff 1] =
          polyToList D.v := by
        conv_rhs => rw [hv]
        rw [hid_trim, polyOpsTrim]
        change trimList 0 [D.v.coeff 0, D.v.coeff 1] = _
        rw [← listToPoly_trimList [D.v.coeff 0, D.v.coeff 1]]
        exact eq_polyToList_of_trim _ (trimList_idem 0 _)
      have hlast_u : ([D.u.coeff 0, D.u.coeff 1, (1 : ZMod 3)]).getLast? ≠ some 0 := by
        simp
      rw [hid_mul, hid_sub, hid_divMod _ _ hlast_u, hf_list, hu_list, hv_list,
        polyOpsMul_eq, ← sq, polyOpsSub_eq, polyOpsDivMod_eq _ _ D.u_monic.ne_zero]
      simp [hrem0, (polyToList_eq_nil_iff (0 : Polynomial (ZMod 3))).mpr rfl]
    have hmem := goodDeg2_mem (D.u.coeff 0) (D.u.coeff 1) (D.v.coeff 0) (D.v.coeff 1) hgood
    have hencD : encodeMumford idBBF3 D =
        ([D.u.coeff 0, D.u.coeff 1, 1],
          polyOpsTrim (bbfFieldOps idBBF3) [D.v.coeff 0, D.v.coeff 1]) := by
      simp only [encodeMumford, encodePoly_eq]
      have hu_list : polyToList D.u = [D.u.coeff 0, D.u.coeff 1, 1] := by
        conv_lhs => rw [hu]
        exact (eq_polyToList_of_trim _ (trim_deg2 _ _)).symm
      have hv_list : polyToList D.v =
          polyOpsTrim (bbfFieldOps idBBF3) [D.v.coeff 0, D.v.coeff 1] := by
        conv_lhs => rw [hv]
        rw [hid_trim, polyOpsTrim]
        change _ = trimList 0 [D.v.coeff 0, D.v.coeff 1]
        rw [← listToPoly_trimList [D.v.coeff 0, D.v.coeff 1]]
        exact (eq_polyToList_of_trim _ (trimList_idem 0 _)).symm
      rw [hu_list, hv_list]
      exact Prod.ext (List.map_id _) (List.map_id _)
    rw [← hencD] at hmem
    rcases List.mem_cons.mp hmem with h2 | hmem
    · exact ⟨2, encodeMumford_injective idBBF3 (h2.trans (encodeMumford_dPolys3 2).symm)⟩
    rcases List.mem_cons.mp hmem with h3 | hmem
    · exact ⟨3, encodeMumford_injective idBBF3 (h3.trans (encodeMumford_dPolys3 3).symm)⟩
    rcases List.mem_cons.mp hmem with h4 | hmem
    · exact ⟨4, encodeMumford_injective idBBF3 (h4.trans (encodeMumford_dPolys3 4).symm)⟩
    have h5 : encodeMumford idBBF3 D = dEnc3 5 := by simpa using hmem
    exact ⟨5, encodeMumford_injective idBBF3 (h5.trans (encodeMumford_dPolys3 5).symm)⟩

/-- Genuine smooth genus-2 Jacobian witness over `𝔽_3`: `y² = X⁵ + 2X⁴ + 2X² + 2`,
with `J ≃ ZMod 7` (`orders = ![1, 1, 1, 7]`, `ξ = 2`) and `toMumford` intertwining
`0`, `+`, `-` with `ReducedMumford.zero`, `cantorAdd`, and `cantorNeg`. -/
noncomputable def witnessCurve3 : Genus2CurveData 3 :=
  { J := ZMod 7
    f := witnessF3
    f_monic := witnessF3_monic
    f_deg := witnessF3_deg
    f_sqfree := witnessF3_sqfree
    orders := ![1, 1, 1, 7]
    orders_pos := fun i ↦ by match i with | 0 | 1 | 2 | 3 => norm_num
    orders_dvd := ⟨by decide, by decide, by decide⟩
    basis := ![0, 0, 0, 1]
    order_basis := fun i ↦ by
      match i with
      | 0 | 1 | 2 =>
        rw [addOrderOf_eq_iff (by norm_num)]
        exact ⟨by decide, fun m hm hpos ↦ by change m < 1 at hm; omega⟩
      | 3 =>
        rw [addOrderOf_eq_iff (by norm_num)]
        refine ⟨by decide, fun m hm hpos hm0 ↦ ?_⟩
        change m < 7 at hm
        have hcases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> revert hm0 <;> decide
    unique_repr := fun D ↦ by
      refine ⟨![0, 0, 0, D.val],
        ⟨fun i ↦ by
          match i with
          | 0 | 1 | 2 => norm_num
          | 3 => exact ZMod.val_lt D, ?_⟩, ?_⟩
      · simp [Fin.sum_univ_four]
      · intro k ⟨hk_lt, hk_eq⟩
        funext i
        match i with
        | 0 => exact (Nat.lt_one_iff.mp (by simpa using hk_lt 0))
        | 1 => exact (Nat.lt_one_iff.mp (by simpa using hk_lt 1))
        | 2 => exact (Nat.lt_one_iff.mp (by simpa using hk_lt 2))
        | 3 =>
          have h3 : D = (k 3 : ZMod 7) := by simpa [Fin.sum_univ_four] using hk_eq
          have hlt : k 3 < 7 := by simpa using hk_lt 3
          rw [← ZMod.val_natCast_of_lt hlt, ← h3]
          rfl
    ξ := 2
    ξ_nonsquare := witness_nonsquare_two_mod3
    toMumford :=
      { toFun := dPolys3
        invFun := fun D ↦ Classical.choose (dPolys3_surj D)
        left_inv := fun k ↦ by
          have h := Classical.choose_spec (dPolys3_surj (dPolys3 k))
          exact dEnc3_inj ((encodeMumford_dPolys3 _).symm.trans
            ((congrArg (encodeMumford idBBF3) h.symm).trans (encodeMumford_dPolys3 k)))
        right_inv := fun D ↦ (Classical.choose_spec (dPolys3_surj D)).symm }
    toMumford_zero := rfl
    toMumford_add := fun x y ↦ by
      apply encodeMumford_injective idBBF3
      have hf_enc : encodePoly idBBF3 witnessF3 = [2, 0, 2, 0, 2, 1] := by
        rw [encodePoly_eq, witnessF3, ← eq_polyToList_of_trim _ (by decide)]
        exact List.map_id _
      have henc := bbfCantorAdd_spec idBBF3 witnessF3 witnessF3_deg (dPolys3 x) (dPolys3 y)
      have hx : encodeMumford idBBF3 (dPolys3 x) = dEnc3 x := encodeMumford_dPolys3 x
      have hy : encodeMumford idBBF3 (dPolys3 y) = dEnc3 y := encodeMumford_dPolys3 y
      have hxy : encodeMumford idBBF3 (dPolys3 (x + y)) = dEnc3 (x + y) :=
        encodeMumford_dPolys3 (x + y)
      rw [hf_enc, hx, hy] at henc
      change encodeMumford idBBF3 (dPolys3 (x + y)) =
        encodeMumford idBBF3 (cantorAdd witnessF3 witnessF3_deg (dPolys3 x) (dPolys3 y))
      rw [hxy, ← henc]
      exact (dEnc3_add x y).symm
    toMumford_neg := fun x ↦ by
      apply encodeMumford_injective idBBF3
      have henc := bbfCantorNeg_spec idBBF3 witnessF3 (dPolys3 x)
      have hx : encodeMumford idBBF3 (dPolys3 x) = dEnc3 x := encodeMumford_dPolys3 x
      have hnx : encodeMumford idBBF3 (dPolys3 (-x)) = dEnc3 (-x) :=
        encodeMumford_dPolys3 (-x)
      rw [hx] at henc
      change encodeMumford idBBF3 (dPolys3 (-x)) =
        encodeMumford idBBF3 (cantorNeg witnessF3 (dPolys3 x))
      rw [hnx, ← henc]
      exact (dEnc3_neg x).symm
    weil_density := fun h ↦ absurd h (by norm_num) }

/-- Joint non-vacuity witness for `thm_main` at `p = 3`, `a = 2`, `r = 2`,
where `target = witnessGen3 ^ (2 : ZMod 3).val` and `f(2 + 2) = f(1) = 1²`. -/
example :
    letI : Fact (Nat.Prime 3) := ⟨by decide⟩
    let res := maurerExtractDH witnessGen3 3 witnessGen3_order witnessDH3 witnessCurve3
      (witnessGen3 ^ (2 : ZMod 3).val) 2
    adviceBitBudget (bitLen 3) = 30 * bitLen 3 + 12 ∧
    res.fst = (2 : ZMod 3) := by
  let _inst : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hsq : IsSquare (witnessCurve3.f.eval ((2 : ZMod 3) + 2)) := by
    refine ⟨1, ?_⟩
    rw [show witnessCurve3.f = witnessF3 from rfl, witnessF3_eq]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow]
    decide
  have hmain := @thm_main _ _ _ witnessGen3 3 ⟨by decide⟩ witnessGen3_order
    witnessDH3 witnessCurve3 (witnessGen3 ^ (2 : ZMod 3).val) 2 2 rfl hsq
  exact ⟨hmain.left, hmain.right.left⟩

end

end Papers.arxiv_2611_22290
