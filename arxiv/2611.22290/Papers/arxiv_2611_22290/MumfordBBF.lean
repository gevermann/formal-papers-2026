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

public import Papers.arxiv_2611_22290.BlackBoxField
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.FieldTheory.Finite.Basic

import Mathlib.Tactic.Ring

/-!
# Genus-2 Mumford Divisors, Cantor's Algorithm, and Black-Box Field Programs

Implements:
1. `ReducedMumford F f`: reduced Mumford representations `(u, v)` for a monic quintic
   `f ∈ F[X]`, with `u` monic, `deg u ≤ 2`, `deg v < deg u`, and `u ∣ v² - f`.
2. `cantorNeg` and `cantorAdd`: Cantor's composition and 1-step reduction on
   `ReducedMumford F f` (`sec_prelim.tex:42–50`), proved to preserve all invariants.
3. Black-box field (`BlackBoxField p Enc`) programs (`sec_prelim.tex:26–33`,
   `sec_reduction.tex:19–29`):
   - `bbfPow` (square-and-multiply), `bbfEvalPoly` (Horner evaluation),
   - `bbfSqrt` (Tonelli–Shanks square root using explicit quadratic non-residue `ξ`),
   - `bbfPolyAdd`, `bbfPolySub`, `bbfPolyMul`, `bbfPolyDivMod`, `bbfPolyXGCD`,
   - `bbfCantorNeg`, `bbfCantorAdd`, `bbfCantorSMul` on `EncodedMumford Enc`,
   each with a soundness theorem showing exact simulation of the `𝔽_p` operation.
-/

namespace Papers.arxiv_2611_22290

public section

open Polynomial

/-! ### Part 1: Extended GCD and Cantor's Algorithm on `Polynomial F` -/

/-- Extended Euclidean algorithm on `Polynomial F`, returning `(g, s, t)` with `g` monic
(or `0` if both inputs are `0`), `g = s * a + t * b`, `g ∣ a`, and `g ∣ b`. -/
noncomputable def polyXGCD {F : Type*} [Field F] [DecidableEq F]
    (a b : Polynomial F) : Polynomial F × Polynomial F × Polynomial F :=
  if hb : b = 0 then
    if a = 0 then (0, 0, 0)
    else
      let invLc := C a.leadingCoeff⁻¹
      (a * invLc, invLc, 0)
  else
    let _ := hb
    let q := a / b
    let r := a % b
    let recRes := polyXGCD b r
    (recRes.1, recRes.2.2, recRes.2.1 - q * recRes.2.2)
termination_by b.natDegree + (if b = 0 then 0 else 1)
decreasing_by
  simp only [hb, ↓reduceIte]
  by_cases hr : a % b = 0
  · simp [hr]
  · simp only [hr, ↓reduceIte]
    by_cases hbd : b.natDegree = 0
    · exfalso
      have hlt : (a % b).degree < 0 :=
        lt_of_lt_of_le (degree_mod_lt a hb) (natDegree_eq_zero_iff_degree_le_zero.mp hbd)
      exact hr (by by_contra h0; exact absurd hlt (not_lt_of_ge (zero_le_degree_iff.mpr h0)))
    · have hlt : (a % b).natDegree < b.natDegree := natDegree_mod_lt a hbd
      omega

lemma polyXGCD_zero {F : Type*} [Field F] [DecidableEq F] (a : Polynomial F) :
    polyXGCD a 0 = if a = 0 then (0, 0, 0) else
      (a * C a.leadingCoeff⁻¹, C a.leadingCoeff⁻¹, 0) := by
  rw [polyXGCD]; simp

lemma polyXGCD_ne_zero {F : Type*} [Field F] [DecidableEq F] {a b : Polynomial F}
    (hb : b ≠ 0) :
    polyXGCD a b =
      let res := polyXGCD b (a % b)
      (res.1, res.2.2, res.2.1 - (a / b) * res.2.2) := by
  rw [polyXGCD]; simp [hb]

lemma polyXGCD_spec {F : Type*} [Field F] [DecidableEq F] (a b : Polynomial F) :
    let res := polyXGCD a b
    res.1 = res.2.1 * a + res.2.2 * b ∧
    res.1 ∣ a ∧ res.1 ∣ b ∧
    (a ≠ 0 ∨ b ≠ 0 → res.1.Monic) := by
  suffices h : ∀ n : ℕ, ∀ a b : Polynomial F,
      b.natDegree + (if b = 0 then 0 else 1) = n →
      let res := polyXGCD a b
      res.1 = res.2.1 * a + res.2.2 * b ∧
      res.1 ∣ a ∧ res.1 ∣ b ∧
      (a ≠ 0 ∨ b ≠ 0 → res.1.Monic) from h _ a b rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hn
    rw [polyXGCD]
    by_cases hb : b = 0
    · simp only [hb, ↓reduceDIte]
      by_cases ha : a = 0
      · simp only [ha, ↓reduceIte]
        exact ⟨by ring, dvd_zero 0, dvd_zero 0, fun h ↦ by rcases h with h | h <;> contradiction⟩
      · simp only [ha, ↓reduceIte]
        have hlc : a.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr ha
        refine ⟨by ring, ?_, dvd_zero _, fun _ ↦ monic_mul_leadingCoeff_inv ha⟩
        refine ⟨C a.leadingCoeff, ?_⟩
        rw [mul_assoc, ← C_mul, inv_mul_cancel₀ hlc, C_1, mul_one]
    · simp only [hb, ↓reduceDIte]
      set r := a % b
      set m := r.natDegree + (if r = 0 then 0 else 1)
      have hm_lt : m < n := by
        rw [← hn]
        simp only [hb, ↓reduceIte]
        by_cases hr : r = 0
        · simp [m, hr]
        · simp only [m, hr, ↓reduceIte]
          by_cases hbd : b.natDegree = 0
          · exfalso
            have hlt : r.degree < 0 :=
              lt_of_lt_of_le (degree_mod_lt a hb) (natDegree_eq_zero_iff_degree_le_zero.mp hbd)
            exact hr (by by_contra h0; exact absurd hlt (not_lt_of_ge (zero_le_degree_iff.mpr h0)))
          · have hlt : r.natDegree < b.natDegree := natDegree_mod_lt a hbd
            omega
      obtain ⟨hbez, hdvd_b, hdvd_r, hmon⟩ := ih m hm_lt b r rfl
      refine ⟨?_, ?_, hdvd_b, fun _ ↦ hmon (Or.inl hb)⟩
      · calc (polyXGCD b r).1 = (polyXGCD b r).2.1 * b + (polyXGCD b r).2.2 * r := hbez
          _ = (polyXGCD b r).2.1 * b + (polyXGCD b r).2.2 * (a - (a / b) * b) := by
            have hdiv : (a / b) * b + r = a := by
              rw [mul_comm]; exact EuclideanDomain.div_add_mod a b
            rw [sub_eq_of_eq_add' hdiv.symm]
          _ = (polyXGCD b r).2.2 * a +
              ((polyXGCD b r).2.1 - (a / b) * (polyXGCD b r).2.2) * b := by ring
      · have hdiv : a = (a / b) * b + r := by
          rw [mul_comm]; exact (EuclideanDomain.div_add_mod a b).symm
        rw [hdiv]
        exact dvd_add (dvd_mul_of_dvd_right hdvd_b _) hdvd_r

/-- Make a nonzero polynomial monic; returns `0` on `0`. -/
noncomputable def monicPart {F : Type*} [Field F] [DecidableEq F]
    (p : Polynomial F) : Polynomial F :=
  if p = 0 then 0 else p * C p.leadingCoeff⁻¹

@[simp]
lemma monicPart_zero {F : Type*} [Field F] [DecidableEq F] :
    monicPart (0 : Polynomial F) = 0 := by
  simp [monicPart]

lemma monicPart_ne_zero {F : Type*} [Field F] [DecidableEq F] {p : Polynomial F}
    (hp : p ≠ 0) : monicPart p = p * C p.leadingCoeff⁻¹ := by
  simp [monicPart, hp]

lemma monicPart_monic {F : Type*} [Field F] [DecidableEq F] {p : Polynomial F}
    (hp : p ≠ 0) : (monicPart p).Monic := by
  simp only [monicPart, hp, ↓reduceIte]
  exact monic_mul_leadingCoeff_inv hp

lemma monicPart_dvd {F : Type*} [Field F] [DecidableEq F] (p : Polynomial F) :
    monicPart p ∣ p := by
  by_cases hp : p = 0
  · simp [monicPart, hp]
  · simp only [monicPart, hp, ↓reduceIte]
    refine ⟨C p.leadingCoeff, ?_⟩
    rw [mul_assoc, ← C_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hp), C_1, mul_one]

lemma monicPart_natDegree {F : Type*} [Field F] [DecidableEq F] (p : Polynomial F) :
    (monicPart p).natDegree = p.natDegree := by
  by_cases hp : p = 0
  · simp [monicPart, hp]
  · simp only [monicPart, hp, ↓reduceIte]
    exact natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hp))

/-- Reduced Mumford representation `(u, v)` of a divisor class in `J_f(F)` for a
monic quintic `f ∈ F[X]` (`sec_prelim.tex:44–46`). -/
structure ReducedMumford (F : Type*) [Field F] (f : Polynomial F) where
  /-- First Mumford polynomial `u` (monic, `deg u ≤ 2`). -/
  u : Polynomial F
  /-- Second Mumford polynomial `v` (`deg v < deg u`). -/
  v : Polynomial F
  u_monic : u.Monic
  u_deg : u.natDegree ≤ 2
  v_deg : v.degree < u.degree
  dvd : u ∣ v ^ 2 - f

@[ext]
lemma ReducedMumford.ext {F : Type*} [Field F] {f : Polynomial F}
    {D₁ D₂ : ReducedMumford F f} (hu : D₁.u = D₂.u) (hv : D₁.v = D₂.v) :
    D₁ = D₂ := by
  cases D₁; cases D₂; simp_all

instance {F : Type*} [Field F] [DecidableEq F] (f : Polynomial F) :
    DecidableEq (ReducedMumford F f) := fun D₁ D₂ ↦
  if h : D₁.u = D₂.u ∧ D₁.v = D₂.v then
    isTrue (ReducedMumford.ext h.1 h.2)
  else
    isFalse (fun heq ↦ h ⟨congrArg ReducedMumford.u heq, congrArg ReducedMumford.v heq⟩)

/-- Identity element `0 = (1, 0)` in `J_f(F)`. -/
noncomputable def ReducedMumford.zero {F : Type*} [Field F] (f : Polynomial F) :
    ReducedMumford F f where
  u := 1
  v := 0
  u_monic := monic_one
  u_deg := by simp
  v_deg := by simp
  dvd := one_dvd _

@[simp] lemma ReducedMumford.zero_u {F : Type*} [Field F] (f : Polynomial F) :
    (ReducedMumford.zero f).u = 1 := by rfl

@[simp] lemma ReducedMumford.zero_v {F : Type*} [Field F] (f : Polynomial F) :
    (ReducedMumford.zero f).v = 0 := by rfl

/-- Affine point `[(a', b) - ∞]` as reduced Mumford divisor `(X - a', b)`
(`sec_prelim.tex:46–47`). -/
noncomputable def affineMumford {F : Type*} [Field F] (f : Polynomial F)
    (a' b : F) (hb : b ^ 2 = f.eval a') : ReducedMumford F f where
  u := X - C a'
  v := C b
  u_monic := monic_X_sub_C a'
  u_deg := by simp
  v_deg := by
    rw [degree_X_sub_C]
    exact lt_of_le_of_lt degree_C_le (by norm_num)
  dvd := by
    rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_pow, eval_C, hb, sub_self]

@[simp] lemma affineMumford_u {F : Type*} [Field F] (f : Polynomial F)
    (a' b : F) (hb : b ^ 2 = f.eval a') : (affineMumford f a' b hb).u = X - C a' := by rfl

@[simp] lemma affineMumford_v {F : Type*} [Field F] (f : Polynomial F)
    (a' b : F) (hb : b ^ 2 = f.eval a') : (affineMumford f a' b hb).v = C b := by rfl

/-- Negation in `J_f(F)`: `-(u, v) = (u, -v)`. -/
noncomputable def cantorNeg {F : Type*} [Field F] (f : Polynomial F)
    (D : ReducedMumford F f) : ReducedMumford F f where
  u := D.u
  v := -D.v
  u_monic := D.u_monic
  u_deg := D.u_deg
  v_deg := by simpa using D.v_deg
  dvd := by simpa using D.dvd

@[simp] lemma cantorNeg_u {F : Type*} [Field F] (f : Polynomial F)
    (D : ReducedMumford F f) : (cantorNeg f D).u = D.u := by rfl

@[simp] lemma cantorNeg_v {F : Type*} [Field F] (f : Polynomial F)
    (D : ReducedMumford F f) : (cantorNeg f D).v = -D.v := by rfl

private lemma poly_div_mul_cancel {F : Type*} [Field F]
    {a b : Polynomial F} (hb : b ≠ 0) (hdvd : b ∣ a) : (a / b) * b = a := by
  classical
  obtain ⟨k, rfl⟩ := hdvd
  rw [mul_comm, mul_div_cancel_left₀ _ hb]

private lemma cantor_comp_dvd {F : Type*} [Field F]
    {f u₁ v₁ u₂ v₂ d s₁ s₂ s₃ V : Polynomial F}
    (hdvd₁ : u₁ ∣ v₁ ^ 2 - f) (hdvd₂ : u₂ ∣ v₂ ^ 2 - f)
    (hd : d = s₁ * u₁ + s₂ * u₂ + s₃ * (v₁ + v₂))
    (hV : d * V = s₁ * u₁ * v₂ + s₂ * u₂ * v₁ + s₃ * (v₁ * v₂ + f)) :
    u₁ * u₂ ∣ d ^ 2 * (V ^ 2 - f) := by
  have hid : d ^ 2 * (V ^ 2 - f) =
      s₁ ^ 2 * u₁ ^ 2 * (v₂ ^ 2 - f) +
      s₂ ^ 2 * u₂ ^ 2 * (v₁ ^ 2 - f) +
      s₃ ^ 2 * (v₁ ^ 2 - f) * (v₂ ^ 2 - f) +
      2 * s₁ * s₂ * u₁ * u₂ * (v₁ * v₂ - f) +
      2 * s₁ * s₃ * u₁ * v₁ * (v₂ ^ 2 - f) +
      2 * s₂ * s₃ * u₂ * v₂ * (v₁ ^ 2 - f) := by
    calc d ^ 2 * (V ^ 2 - f) = (d * V) ^ 2 - d ^ 2 * f := by ring
      _ = (s₁ * u₁ * v₂ + s₂ * u₂ * v₁ + s₃ * (v₁ * v₂ + f)) ^ 2 -
            (s₁ * u₁ + s₂ * u₂ + s₃ * (v₁ + v₂)) ^ 2 * f := by rw [hV, hd]
      _ = _ := by ring
  rw [hid]
  obtain ⟨k₁, hk₁⟩ := hdvd₁
  obtain ⟨k₂, hk₂⟩ := hdvd₂
  refine ⟨s₁ ^ 2 * u₁ * k₂ + s₂ ^ 2 * u₂ * k₁ + s₃ ^ 2 * k₁ * k₂ +
      2 * s₁ * s₂ * (v₁ * v₂ - f) + 2 * s₁ * s₃ * v₁ * k₂ + 2 * s₂ * s₃ * v₂ * k₁, ?_⟩
  rw [hk₁, hk₂]
  ring

private lemma cantor_comp_invariants {F : Type*} [Field F] [DecidableEq F]
    (f : Polynomial F) (D₁ D₂ : ReducedMumford F f) :
    let res₁ := polyXGCD D₁.u D₂.u
    let res₂ := polyXGCD res₁.1 (D₁.v + D₂.v)
    let s₁ := res₂.2.1 * res₁.2.1
    let s₂ := res₂.2.1 * res₁.2.2
    let s₃ := res₂.2.2
    let u₀ := (D₁.u * D₂.u) / (res₂.1 * res₂.1)
    let V := (s₁ * D₁.u * D₂.v + s₂ * D₂.u * D₁.v + s₃ * (D₁.v * D₂.v + f)) / res₂.1
    let u := monicPart u₀
    let v := V % u
    u.Monic ∧ u.natDegree ≤ 4 ∧ v.degree < u.degree ∧ u ∣ v ^ 2 - f := by
  intro res₁ res₂ s₁ s₂ s₃ u₀ V u v
  have hu₁_ne : D₁.u ≠ 0 := D₁.u_monic.ne_zero
  have hu₂_ne : D₂.u ≠ 0 := D₂.u_monic.ne_zero
  obtain ⟨h1_bez, h1_u₁, h1_u₂, _⟩ := polyXGCD_spec D₁.u D₂.u
  obtain ⟨h2_bez, h2_d₁, h2_vsum, _⟩ := polyXGCD_spec res₁.1 (D₁.v + D₂.v)
  set d := res₂.1
  have hd_u₁ : d ∣ D₁.u := h2_d₁.trans h1_u₁
  have hd_u₂ : d ∣ D₂.u := h2_d₁.trans h1_u₂
  have hd_ne : d ≠ 0 := fun h0 ↦ hu₁_ne (zero_dvd_iff.mp (h0 ▸ hd_u₁))
  have hd2_dvd : d * d ∣ D₁.u * D₂.u := mul_dvd_mul hd_u₁ hd_u₂
  have hu₀_mul : u₀ * (d * d) = D₁.u * D₂.u :=
    poly_div_mul_cancel (mul_ne_zero hd_ne hd_ne) hd2_dvd
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hu₀_mul
    exact mul_ne_zero hu₁_ne hu₂_ne hu₀_mul.symm
  have hu_monic : u.Monic := monicPart_monic hu₀_ne
  have hu_le : u.natDegree ≤ 4 := by
    rw [monicPart_natDegree]
    have h1 : u₀.natDegree + (d * d).natDegree = (D₁.u * D₂.u).natDegree := by
      rw [← natDegree_mul hu₀_ne (mul_ne_zero hd_ne hd_ne), hu₀_mul]
    have h2 : (D₁.u * D₂.u).natDegree ≤ D₁.u.natDegree + D₂.u.natDegree := natDegree_mul_le
    have := D₁.u_deg; have := D₂.u_deg
    omega
  have hv_deg : v.degree < u.degree := degree_mod_lt V hu_monic.ne_zero
  have hd_eq : d = s₁ * D₁.u + s₂ * D₂.u + s₃ * (D₁.v + D₂.v) := by
    calc d = res₂.2.1 * res₁.1 + res₂.2.2 * (D₁.v + D₂.v) := h2_bez
      _ = res₂.2.1 * (res₁.2.1 * D₁.u + res₁.2.2 * D₂.u) + res₂.2.2 * (D₁.v + D₂.v) := by
        rw [← h1_bez]
      _ = s₁ * D₁.u + s₂ * D₂.u + s₃ * (D₁.v + D₂.v) := by
        dsimp only [s₁, s₂, s₃]; ring
  have hd_dvd_num : d ∣ s₁ * D₁.u * D₂.v + s₂ * D₂.u * D₁.v + s₃ * (D₁.v * D₂.v + f) := by
    refine dvd_add (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd_u₁ _) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd_u₂ _) _)) ?_
    refine dvd_mul_of_dvd_right ?_ _
    have hv1f : d ∣ D₁.v ^ 2 - f := hd_u₁.trans D₁.dvd
    have hid : D₁.v * D₂.v + f = D₁.v * (D₁.v + D₂.v) - (D₁.v ^ 2 - f) := by ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_right h2_vsum _) hv1f
  have hV_eq : d * V = s₁ * D₁.u * D₂.v + s₂ * D₂.u * D₁.v + s₃ * (D₁.v * D₂.v + f) := by
    have hd_ne' : res₂.1 ≠ 0 := hd_ne
    have hd_dvd' : res₂.1 ∣ s₁ * D₁.u * D₂.v + s₂ * D₂.u * D₁.v +
        s₃ * (D₁.v * D₂.v + f) := hd_dvd_num
    change res₂.1 * ((s₁ * D₁.u * D₂.v + s₂ * D₂.u * D₁.v +
      s₃ * (D₁.v * D₂.v + f)) / res₂.1) = _
    rw [mul_comm]
    exact poly_div_mul_cancel hd_ne' hd_dvd'
  have hcomp := cantor_comp_dvd D₁.dvd D₂.dvd hd_eq hV_eq
  have hu₀_dvd : u₀ ∣ V ^ 2 - f := by
    rw [← hu₀_mul, ← sq] at hcomp
    obtain ⟨k, hk⟩ := hcomp
    refine ⟨k, mul_right_cancel₀ (pow_ne_zero 2 hd_ne) ?_⟩
    linear_combination hk
  have hu_dvd_V : u ∣ V ^ 2 - f := (monicPart_dvd u₀).trans hu₀_dvd
  have hv_mod : V - v = u * (V / u) :=
    sub_eq_of_eq_add (EuclideanDomain.div_add_mod V u).symm
  have hdiff : (v ^ 2 - f) - (V ^ 2 - f) = -(V - v) * (V + v) := by ring
  have hu_dvd_diff : u ∣ (v ^ 2 - f) - (V ^ 2 - f) := by
    rw [hdiff, hv_mod]; exact ⟨-(V / u) * (V + v), by ring⟩
  have hu_dvd : u ∣ v ^ 2 - f := by
    have h := dvd_add hu_dvd_diff hu_dvd_V
    rwa [sub_add_cancel] at h
  exact ⟨hu_monic, hu_le, hv_deg, hu_dvd⟩

private lemma cantor_red_invariants {F : Type*} [Field F] [DecidableEq F]
    (f : Polynomial F) (hf_deg : f.natDegree = 5)
    {u v : Polynomial F} (hu_ne : u ≠ 0) (hu_gt : 2 < u.natDegree) (hu_le : u.natDegree ≤ 4)
    (hv_deg : v.degree < u.degree) (hu_dvd : u ∣ v ^ 2 - f) :
    let u' := monicPart ((f - v ^ 2) / u)
    let v' := (-v) % u'
    u'.Monic ∧ u'.natDegree ≤ 2 ∧ v'.degree < u'.degree ∧ u' ∣ v' ^ 2 - f := by
  intro u' v'
  have hv_nat : v.natDegree ≤ 3 := by
    by_cases hv0 : v = 0
    · simp [hv0]
    · have h := natDegree_lt_natDegree hv0 hv_deg
      omega
  have hv2_even : Even (v ^ 2).natDegree ∨ v ^ 2 = 0 := by
    by_cases hv0 : v = 0
    · right; simp [hv0]
    · left; rw [natDegree_pow]; exact ⟨v.natDegree, by omega⟩
  have hne : f - v ^ 2 ≠ 0 := by
    intro h0
    have heq : f = v ^ 2 := sub_eq_zero.mp h0
    rcases hv2_even with ⟨m, hm⟩ | h0'
    · rw [heq, hm] at hf_deg; omega
    · rw [heq, h0', natDegree_zero] at hf_deg; omega
  have hu_dvd_sub : u ∣ f - v ^ 2 := by
    rw [← neg_sub]; exact dvd_neg.mpr hu_dvd
  have hmul : ((f - v ^ 2) / u) * u = f - v ^ 2 := poly_div_mul_cancel hu_ne hu_dvd_sub
  have hdiv_ne : (f - v ^ 2) / u ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hmul; exact hne hmul.symm
  have hu'_monic : u'.Monic := monicPart_monic hdiv_ne
  have hu'_deg : u'.natDegree ≤ 2 := by
    rw [monicPart_natDegree]
    have hnat : ((f - v ^ 2) / u).natDegree + u.natDegree = (f - v ^ 2).natDegree := by
      rw [← natDegree_mul hdiv_ne hu_ne, hmul]
    by_cases hu3 : u.natDegree = 3
    · have hv_nat3 : v.natDegree ≤ 2 := by
        by_cases hv0 : v = 0
        · simp [hv0]
        · have h := natDegree_lt_natDegree hv0 hv_deg
          omega
      have hdeg_le5 : (f - v ^ 2).natDegree ≤ 5 := by
        refine (natDegree_sub_le f (v ^ 2)).trans (max_le (by omega) ?_)
        exact (natDegree_pow_le).trans (by omega)
      omega
    · have hdeg_le : (f - v ^ 2).natDegree ≤ 6 := by
        refine (natDegree_sub_le f (v ^ 2)).trans (max_le (by omega) ?_)
        exact (natDegree_pow_le).trans (by omega)
      omega
  have hv'_deg : v'.degree < u'.degree := degree_mod_lt (-v) hu'_monic.ne_zero
  have hu'_dvd_v : u' ∣ (-v) ^ 2 - f := by
    have h1 : (f - v ^ 2) / u ∣ f - v ^ 2 := ⟨u, hmul.symm⟩
    have h2 : u' ∣ f - v ^ 2 := (monicPart_dvd _).trans h1
    have h3 : u' ∣ v ^ 2 - f := by rw [← neg_sub]; exact dvd_neg.mpr h2
    simpa using h3
  have hv'_mod : (-v) - v' = u' * ((-v) / u') :=
    sub_eq_of_eq_add (EuclideanDomain.div_add_mod (-v) u').symm
  have hdiff' : (v' ^ 2 - f) - ((-v) ^ 2 - f) = -((-v) - v') * ((-v) + v') := by ring
  have hu'_dvd_diff : u' ∣ (v' ^ 2 - f) - ((-v) ^ 2 - f) := by
    rw [hdiff', hv'_mod]; exact ⟨-((-v) / u') * ((-v) + v'), by ring⟩
  have hu'_dvd : u' ∣ v' ^ 2 - f := by
    have h := dvd_add hu'_dvd_diff hu'_dvd_v
    rwa [sub_add_cancel] at h
  exact ⟨hu'_monic, hu'_deg, hv'_deg, hu'_dvd⟩

/-- Cantor's addition on `ReducedMumford F f` for a monic quintic `f ∈ F[X]`
(`sec_prelim.tex:47–48`, composition + 1-step reduction). -/
noncomputable def cantorAdd {F : Type*} [Field F] [DecidableEq F] (f : Polynomial F)
    (hf_deg : f.natDegree = 5)
    (D₁ D₂ : ReducedMumford F f) : ReducedMumford F f :=
  if D₁.u = 1 then D₂
  else if D₂.u = 1 then D₁
  else
    let res₁ := polyXGCD D₁.u D₂.u
    let res₂ := polyXGCD res₁.1 (D₁.v + D₂.v)
    let s₁ := res₂.2.1 * res₁.2.1
    let s₂ := res₂.2.1 * res₁.2.2
    let s₃ := res₂.2.2
    let u₀ := (D₁.u * D₂.u) / (res₂.1 * res₂.1)
    let V := (s₁ * D₁.u * D₂.v + s₂ * D₂.u * D₁.v + s₃ * (D₁.v * D₂.v + f)) / res₂.1
    let u := monicPart u₀
    let v := V % u
    if hu_deg : u.natDegree ≤ 2 then
      { u := u
        v := v
        u_monic := (cantor_comp_invariants f D₁ D₂).1
        u_deg := hu_deg
        v_deg := (cantor_comp_invariants f D₁ D₂).2.2.1
        dvd := (cantor_comp_invariants f D₁ D₂).2.2.2 }
    else
      let hcomp := cantor_comp_invariants f D₁ D₂
      have hu_gt : 2 < u.natDegree := Nat.lt_of_not_le hu_deg
      let hred := cantor_red_invariants f hf_deg hcomp.1.ne_zero hu_gt
        hcomp.2.1 hcomp.2.2.1 hcomp.2.2.2
      { u := monicPart ((f - v ^ 2) / u)
        v := (-v) % monicPart ((f - v ^ 2) / u)
        u_monic := hred.1
        u_deg := hred.2.1
        v_deg := hred.2.2.1
        dvd := hred.2.2.2 }

lemma cantorAdd_pair_eq {F : Type*} [Field F] [DecidableEq F] (f : Polynomial F)
    (hf_deg : f.natDegree = 5) (D₁ D₂ : ReducedMumford F f) :
    let res := cantorAdd f hf_deg D₁ D₂
    (res.u, res.v) =
      if D₁.u = 1 then (D₂.u, D₂.v)
      else if D₂.u = 1 then (D₁.u, D₁.v)
      else
        let res₁ := polyXGCD D₁.u D₂.u
        let res₂ := polyXGCD res₁.1 (D₁.v + D₂.v)
        let s₁ := res₂.2.1 * res₁.2.1
        let s₂ := res₂.2.1 * res₁.2.2
        let s₃ := res₂.2.2
        let u₀ := (D₁.u * D₂.u) / (res₂.1 * res₂.1)
        let V := (s₁ * D₁.u * D₂.v + s₂ * D₂.u * D₁.v + s₃ * (D₁.v * D₂.v + f)) / res₂.1
        let u := monicPart u₀
        let v := V % u
        if u.natDegree ≤ 2 then (u, v)
        else
          let u' := monicPart ((f - v ^ 2) / u)
          (u', (-v) % u') := by
  unfold cantorAdd
  by_cases h1 : D₁.u = 1
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : D₂.u = 1
    · simp [h2]
    · simp only [h2, ↓reduceIte]
      split_ifs <;> rfl

/-! ### Part 2: Black-Box Field Scalar, Polynomial, and Cantor Programs -/

/-- Square-and-multiply exponentiation in a `BlackBoxField p Enc`. -/
def bbfPow {p : ℕ} [Fact p.Prime] {Enc : Type*} (bbf : BlackBoxField p Enc)
    (x : Enc) (n : ℕ) : Enc :=
  (sqMulWithCount bbf.mulOp bbf.oneEnc x n).fst

lemma bbfPow_spec {p : ℕ} [Fact p.Prime] {Enc : Type*} (bbf : BlackBoxField p Enc)
    (a : ZMod p) (n : ℕ) :
    bbfPow bbf (bbf.encode a) n = bbf.encode (a ^ n) :=
  sqMulWithCount_fst_bbf bbf a n

/-- Encode a natural number `n` into `BlackBoxField p Enc` in `O(log n)` additions. -/
def bbfEncodeNat {p : ℕ} [Fact p.Prime] {Enc : Type*} (bbf : BlackBoxField p Enc) :
    ℕ → Enc
  | 0 => bbf.zeroEnc
  | n + 1 =>
    let half := bbfEncodeNat bbf ((n + 1) / 2)
    let dbl := bbf.addOp half half
    if (n + 1) % 2 = 0 then dbl else bbf.addOp dbl bbf.oneEnc
termination_by n => n

lemma bbfEncodeNat_spec {p : ℕ} [Fact p.Prime] {Enc : Type*} (bbf : BlackBoxField p Enc)
    (n : ℕ) : bbfEncodeNat bbf n = bbf.encode (n : ZMod p) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | m
    · simp [bbfEncodeNat, bbf.zero_spec]
    · set k := m + 1
      have hhalf_lt : k / 2 < k := Nat.div_lt_self (Nat.succ_pos m) (by norm_num)
      have ih_half := ih (k / 2) hhalf_lt
      rw [bbfEncodeNat]
      rw [ih_half, bbf.add_spec]
      split_ifs with heven
      · congr 1
        have h : k = k / 2 + k / 2 := by omega
        conv_rhs => rw [h, Nat.cast_add]
      · rw [bbf.one_spec, bbf.add_spec]
        congr 1
        have h : k = k / 2 + k / 2 + 1 := by omega
        conv_rhs => rw [h, Nat.cast_add, Nat.cast_add, Nat.cast_one]

/-- Encode an explicit constant `c : ZMod p` into `BlackBoxField p Enc`. -/
def bbfEncodeZMod {p : ℕ} [Fact p.Prime] {Enc : Type*} (bbf : BlackBoxField p Enc)
    (c : ZMod p) : Enc :=
  bbfEncodeNat bbf c.val

lemma bbfEncodeZMod_spec {p : ℕ} [Fact p.Prime] {Enc : Type*} (bbf : BlackBoxField p Enc)
    (c : ZMod p) : bbfEncodeZMod bbf c = bbf.encode c := by
  rw [bbfEncodeZMod, bbfEncodeNat_spec, ZMod.natCast_zmod_val]

/-- Two-adic valuation `S` and odd part `Q` of `p - 1 = Q * 2^S`. -/
def twoAdicSplit (n : ℕ) : ℕ × ℕ :=
  if n = 0 then (0, 0)
  else if n % 2 = 0 then
    let r := twoAdicSplit (n / 2)
    (r.1 + 1, r.2)
  else (0, n)
termination_by n

lemma twoAdicSplit_spec (n : ℕ) (hn : 0 < n) :
    let r := twoAdicSplit n
    n = r.2 * 2 ^ r.1 ∧ r.2 % 2 = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [twoAdicSplit]
    have hne : n ≠ 0 := hn.ne'
    simp only [hne, ↓reduceIte]
    split_ifs with heven
    · have hpos : 0 < n / 2 := Nat.div_pos (by omega) (by norm_num)
      have hlt : n / 2 < n := Nat.div_lt_self hn (by norm_num)
      obtain ⟨hmul, hodd⟩ := ih (n / 2) hlt hpos
      refine ⟨?_, hodd⟩
      dsimp only
      rw [pow_succ', ← mul_assoc, mul_comm _ 2, mul_assoc, ← hmul]
      omega
    · simp; omega

private def findLeastSqPow {p : ℕ} [Fact p.Prime] {Enc : Type*} [DecidableEq Enc]
    (bbf : BlackBoxField p Enc) (t : Enc) (i bound : ℕ) : ℕ :=
  if i ≥ bound then bound
  else if t == bbf.oneEnc then i
  else findLeastSqPow bbf (bbf.mulOp t t) (i + 1) bound
termination_by bound - i

private lemma findLeastSqPow_spec {p : ℕ} [Fact p.Prime] {Enc : Type*} [DecidableEq Enc]
    (bbf : BlackBoxField p Enc) (a : ZMod p) (i bound : ℕ) (hib : i ≤ bound)
    (ha_ne : a ≠ 1) (hpow : a ^ (2 ^ (bound - i)) = 1) :
    let j := findLeastSqPow bbf (bbf.encode a) i bound
    i ≤ j ∧ j ≤ bound ∧
    (i < j → a ^ (2 ^ (j - i - 1)) = -1) ∧ a ^ (2 ^ (j - i)) = 1 := by
  suffices h : ∀ d : ℕ, ∀ (a : ZMod p) (i : ℕ), bound - i = d → i ≤ bound →
      a ≠ 1 → a ^ (2 ^ (bound - i)) = 1 →
      let j := findLeastSqPow bbf (bbf.encode a) i bound
      i ≤ j ∧ j ≤ bound ∧
      (i < j → a ^ (2 ^ (j - i - 1)) = -1) ∧ a ^ (2 ^ (j - i)) = 1 from
    h (bound - i) a i rfl hib ha_ne hpow
  intro d
  induction d with
  | zero =>
    intro a i hd hib ha_ne hpow
    have heq : i = bound := by omega
    subst heq
    rw [findLeastSqPow]
    simp only [ge_iff_le, le_refl, ↓reduceIte, lt_self_iff_false, IsEmpty.forall_iff,
      Nat.sub_self, pow_zero, pow_one, true_and]
    simpa using hpow
  | succ d ih =>
    intro a i hd hib ha_ne hpow
    have hlt : i < bound := by omega
    rw [findLeastSqPow]
    simp only [ge_iff_le, not_le_of_gt hlt, ↓reduceIte]
    have hne_enc : (bbf.encode a == bbf.oneEnc) = false := by
      rw [beq_eq_false_iff_ne, bbf.one_spec]
      exact fun heq ↦ ha_ne (bbf.encode.injective heq)
    simp only [hne_enc, Bool.false_eq_true, ↓reduceIte]
    rw [bbf.mul_spec, ← sq]
    by_cases ha2 : a ^ 2 = 1
    · have hrec : findLeastSqPow bbf (bbf.encode (a ^ 2)) (i + 1) bound = i + 1 := by
        rw [findLeastSqPow]
        by_cases h1 : i + 1 ≥ bound
        · simp [h1]; omega
        · simp [h1, bbf.one_spec, ha2]
      rw [hrec]
      refine ⟨by omega, by omega, fun _ ↦ ?_, ?_⟩
      · simp only [show i + 1 - i - 1 = 0 by omega, pow_zero, pow_one]
        rcases sq_eq_one_iff.mp ha2 with h1 | hneg1
        · exact absurd h1 ha_ne
        · exact hneg1
      · simp [ha2]
    · have hd' : bound - (i + 1) = d := by omega
      have hpow' : (a ^ 2) ^ (2 ^ (bound - (i + 1))) = 1 := by
        rw [← pow_mul, ← pow_succ', show bound - (i + 1) + 1 = bound - i by omega]
        exact hpow
      obtain ⟨hj_ge, hj_le, hj_neg, hj_one⟩ := ih (a ^ 2) (i + 1) hd' (by omega) ha2 hpow'
      refine ⟨by omega, hj_le, fun _ ↦ ?_, ?_⟩
      · by_cases heq1 : findLeastSqPow bbf (bbf.encode (a ^ 2)) (i + 1) bound = i + 1
        · rw [heq1] at hj_one
          have ha2_eq : a ^ 2 = 1 := by simpa using hj_one
          exact absurd ha2_eq ha2
        · have hlt1 : i + 1 < findLeastSqPow bbf (bbf.encode (a ^ 2)) (i + 1) bound := by omega
          have hneg := hj_neg hlt1
          rw [← pow_mul, ← pow_succ'] at hneg
          rwa [show findLeastSqPow bbf (bbf.encode (a ^ 2)) (i + 1) bound - (i + 1) - 1 + 1 =
            findLeastSqPow bbf (bbf.encode (a ^ 2)) (i + 1) bound - i - 1 by omega] at hneg
      · rw [← pow_mul] at hj_one
        rwa [show 2 * 2 ^ (findLeastSqPow bbf (bbf.encode (a ^ 2)) (i + 1) bound - (i + 1)) =
          2 ^ (findLeastSqPow bbf (bbf.encode (a ^ 2)) (i + 1) bound - i) by
          rw [← pow_succ']; congr 1; omega] at hj_one

private def tonelliLoop {p : ℕ} [Fact p.Prime] {Enc : Type*} [DecidableEq Enc]
    (bbf : BlackBoxField p Enc) : ℕ → Enc → Enc → Enc → Enc
  | 0, _, _, r => r
  | m + 1, c, t, r =>
    if t == bbf.oneEnc then r
    else
      let i := findLeastSqPow bbf t 0 m
      let b := bbfPow bbf c (2 ^ (m - i))
      let c' := bbf.mulOp b b
      let t' := bbf.mulOp t c'
      let r' := bbf.mulOp r b
      if i ≤ m then tonelliLoop bbf i c' t' r' else r
termination_by m => m

private lemma tonelliLoop_spec {p : ℕ} [Fact p.Prime] {Enc : Type*} [DecidableEq Enc]
    (bbf : BlackBoxField p Enc) (w : ZMod p) :
    ∀ (M : ℕ) (c t r : ZMod p),
      0 < M →
      r ^ 2 = t * w →
      t ^ (2 ^ (M - 1)) = 1 →
      c ^ (2 ^ (M - 1)) = -1 →
      ∃ b : ZMod p,
        tonelliLoop bbf M (bbf.encode c) (bbf.encode t) (bbf.encode r) = bbf.encode b ∧
        b ^ 2 = w := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro c t r hM hinv_r hinv_t hinv_c
    rcases M with _ | m
    · omega
    · rw [tonelliLoop]
      by_cases ht1 : t = 1
      · simp only [ht1, bbf.one_spec, beq_self_eq_true, ↓reduceIte]
        refine ⟨r, rfl, ?_⟩
        rw [hinv_r, ht1, one_mul]
      · have hne : (bbf.encode t == bbf.oneEnc) = false := by
          rw [beq_eq_false_iff_ne, bbf.one_spec]
          exact fun heq ↦ ht1 (bbf.encode.injective heq)
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have hfind := findLeastSqPow_spec bbf t 0 m (Nat.zero_le m) ht1 (by simpa using hinv_t)
        set i := findLeastSqPow bbf (bbf.encode t) 0 m
        rcases hfind with ⟨_, hi_le, hi_neg, hi_one⟩
        have hi_pos : 0 < i := by
          by_contra hi0
          have heq0 : i = 0 := by omega
          rw [heq0, Nat.sub_zero, pow_zero, pow_one] at hi_one
          exact ht1 hi_one
        simp only [hi_le, ↓reduceIte]
        have hb_enc : bbfPow bbf (bbf.encode c) (2 ^ (m - i)) =
            bbf.encode (c ^ (2 ^ (m - i))) := bbfPow_spec bbf c _
        set b := c ^ (2 ^ (m - i))
        set c' := b ^ 2
        set t' := t * c'
        set r' := r * b
        have hc'_enc : bbf.mulOp (bbf.encode b) (bbf.encode b) = bbf.encode c' := by
          simpa [sq, c'] using bbf.mul_spec b b
        have ht'_enc : bbf.mulOp (bbf.encode t) (bbf.encode c') = bbf.encode t' :=
          bbf.mul_spec t c'
        have hr'_enc : bbf.mulOp (bbf.encode r) (bbf.encode b) = bbf.encode r' :=
          bbf.mul_spec r b
        rw [hb_enc, hc'_enc, ht'_enc, hr'_enc]
        refine ih i (by omega) c' t' r' hi_pos ?_ ?_ ?_
        · calc r' ^ 2 = r ^ 2 * b ^ 2 := by ring
            _ = (t * w) * c' := by rw [hinv_r]
            _ = t' * w := by ring
        · have hc'_pow : c' ^ (2 ^ (i - 1)) = -1 := by
            dsimp only [c', b]
            have hexp : 2 ^ (m - i) * (2 * 2 ^ (i - 1)) = 2 ^ m := by
              rw [← pow_succ', show i - 1 + 1 = i by omega, ← pow_add,
                show m - i + i = m by omega]
            rw [← pow_mul, ← pow_mul, hexp]
            simpa using hinv_c
          have ht_neg : t ^ (2 ^ (i - 1)) = -1 := by simpa using hi_neg hi_pos
          rw [mul_pow, ht_neg, hc'_pow]
          ring
        · dsimp only [c', b]
          have hexp : 2 ^ (m - i) * (2 * 2 ^ (i - 1)) = 2 ^ m := by
            rw [← pow_succ', show i - 1 + 1 = i by omega, ← pow_add,
              show m - i + i = m by omega]
          rw [← pow_mul, ← pow_mul, hexp]
          simpa using hinv_c

/-- Tonelli–Shanks square root in `BlackBoxField p Enc` using explicit quadratic
non-residue `ξ` (`sec_prelim.tex:31–32`, `sec_reduction.tex:22–23`). -/
def bbfSqrt {p : ℕ} [Fact p.Prime] {Enc : Type*} [DecidableEq Enc]
    (bbf : BlackBoxField p Enc) (ξ : ZMod p) (w : Enc) : Enc :=
  if w == bbf.zeroEnc then bbf.zeroEnc
  else
    let sp := twoAdicSplit (p - 1)
    let S := sp.1
    let Q := sp.2
    let z := bbfPow bbf (bbfEncodeZMod bbf ξ) Q
    let t := bbfPow bbf w Q
    let r := bbfPow bbf w ((Q + 1) / 2)
    tonelliLoop bbf S z t r

lemma bbfSqrt_spec {p : ℕ} [Fact p.Prime] {Enc : Type*} [DecidableEq Enc]
    (bbf : BlackBoxField p Enc) (hp_odd : p ≠ 2) (ξ : ZMod p) (hξ : ¬IsSquare ξ)
    (w : ZMod p) (hw : IsSquare w) :
    ∃ b : ZMod p, bbfSqrt bbf ξ (bbf.encode w) = bbf.encode b ∧ b ^ 2 = w := by
  rw [bbfSqrt]
  by_cases hw0 : w = 0
  · subst hw0
    simp only [bbf.zero_spec, beq_self_eq_true, ↓reduceIte]
    exact ⟨0, rfl, by ring⟩
  · have hne : (bbf.encode w == bbf.zeroEnc) = false := by
      rw [beq_eq_false_iff_ne, bbf.zero_spec]
      exact fun heq ↦ hw0 (bbf.encode.injective heq)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hp_prime : p.Prime := Fact.out
    have hp_pos : 0 < p - 1 := by have := hp_prime.two_le; omega
    obtain ⟨hmul, hodd⟩ := twoAdicSplit_spec (p - 1) hp_pos
    set S := (twoAdicSplit (p - 1)).1
    set Q := (twoAdicSplit (p - 1)).2
    have hS_pos : 0 < S := by
      by_contra hS0
      have heq0 : S = 0 := by omega
      rw [heq0, pow_zero, mul_one] at hmul
      have hp_even : (p - 1) % 2 = 0 := by
        have := hp_prime.eq_two_or_odd
        rcases this with rfl | hodd_p
        · exact absurd rfl hp_odd
        · omega
      omega
    rw [bbfEncodeZMod_spec, bbfPow_spec, bbfPow_spec, bbfPow_spec]
    have hinv_r : (w ^ ((Q + 1) / 2)) ^ 2 = w ^ Q * w := by
      rw [← pow_mul, show (Q + 1) / 2 * 2 = Q + 1 by omega, pow_succ]
    have hp_even_sub : 2 * ((p - 1) / 2) = p - 1 := by
      have := hp_prime.eq_two_or_odd
      rcases this with rfl | h <;> [exact absurd rfl hp_odd; omega]
    have hw_euler : w ^ ((p - 1) / 2) = 1 := by
      obtain ⟨s, rfl⟩ := hw
      have hs_ne : s ≠ 0 := fun h0 ↦ hw0 (by simp [h0])
      rw [← sq, ← pow_mul, hp_even_sub]
      exact ZMod.pow_card_sub_one_eq_one hs_ne
    have hξ_ne : ξ ≠ 0 := fun h0 ↦ hξ ⟨0, by simp [h0]⟩
    have hξ_euler : ξ ^ ((p - 1) / 2) = -1 := by
      have hsq : (ξ ^ ((p - 1) / 2)) ^ 2 = 1 := by
        rw [← pow_mul, show (p - 1) / 2 * 2 = p - 1 by omega]
        exact ZMod.pow_card_sub_one_eq_one hξ_ne
      rcases sq_eq_one_iff.mp hsq with h1 | hneg1
      · exfalso
        have hnot : ¬IsSquare (Units.mk0 ξ hξ_ne) := fun ⟨u, hu⟩ ↦
          hξ ⟨u.1, by simpa [Units.ext_iff] using hu⟩
        obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
        obtain ⟨k, hk⟩ := hg (Units.mk0 ξ hξ_ne)
        change g ^ k = Units.mk0 ξ hξ_ne at hk
        have hk_odd : k % 2 = 1 := by
          by_contra hk_even
          have hev : k = 2 * (k / 2) := by omega
          apply hnot
          refine ⟨g ^ (k / 2), ?_⟩
          rw [← hk, ← zpow_add, ← two_mul, ← hev]
        have hg_ord : orderOf g = p - 1 := by
          rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
            ZMod.card_units_eq_totient, Nat.totient_prime hp_prime]
        have hgk : (g ^ ((p - 1) / 2)) ^ k = 1 := by
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hk]
          ext; simpa using h1
        have hg_half_ne : g ^ ((p - 1) / 2) ≠ 1 := by
          intro h1'
          have hdvd := orderOf_dvd_of_pow_eq_one h1'
          rw [hg_ord] at hdvd
          have hle := Nat.le_of_dvd (by omega) hdvd
          omega
        have hg_half_sq : (g ^ ((p - 1) / 2)) ^ 2 = 1 := by
          rw [← pow_mul, show (p - 1) / 2 * 2 = p - 1 by omega, ← hg_ord, pow_orderOf_eq_one]
        have hg_half_neg : (g ^ ((p - 1) / 2) : ZMod p) = -1 := by
          rcases sq_eq_one_iff.mp (congrArg Units.val hg_half_sq) with h1' | hneg
          · exact absurd (Units.ext h1') hg_half_ne
          · exact hneg
        have hval : ((g ^ ((p - 1) / 2) : (ZMod p)ˣ) : ZMod p) ^ k = (-1 : ZMod p) ^ k := by
          simp [hg_half_neg]
        have hk1 : ((-1 : ZMod p) ^ k) = -1 := by
          rw [show k = 2 * (k / 2) + 1 by omega, zpow_add₀ (by norm_num),
            zpow_mul, show (-1 : ZMod p) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul, zpow_one]
        have h1_eq_neg1 : (1 : ZMod p) = -1 := by
          have := congrArg Units.val hgk
          rw [Units.val_zpow_eq_zpow_val, hval, hk1, Units.val_one] at this
          exact this.symm
        have hp2 : (2 : ZMod p) = 0 := by linear_combination h1_eq_neg1
        have hdvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hp2
        have hle2 : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd2
        have := hp_prime.two_le
        omega
      · exact hneg1
    have hexp : Q * 2 ^ (S - 1) = (p - 1) / 2 := by
      have h2 : 2 ^ (S - 1) * 2 = 2 ^ S := by
        rw [← pow_succ, show S - 1 + 1 = S by omega]
      have h2m : 2 * (Q * 2 ^ (S - 1)) = p - 1 := by
        calc 2 * (Q * 2 ^ (S - 1)) = Q * (2 ^ (S - 1) * 2) := by ring
          _ = Q * 2 ^ S := by rw [h2]
          _ = p - 1 := hmul.symm
      omega
    have hinv_t : (w ^ Q) ^ (2 ^ (S - 1)) = 1 := by
      rw [← pow_mul, hexp]; exact hw_euler
    have hinv_c : (ξ ^ Q) ^ (2 ^ (S - 1)) = -1 := by
      rw [← pow_mul, hexp]; exact hξ_euler
    exact tonelliLoop_spec bbf w S (ξ ^ Q) (w ^ Q) (w ^ ((Q + 1) / 2))
      hS_pos hinv_r hinv_t hinv_c


end

end Papers.arxiv_2611_22290
