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

public import Papers.arxiv_2611_22290.PolyBBF

import Mathlib.Tactic.Ring

/-!
# Encoded Cantor Arithmetic over Black-Box Fields

Proves `polyOpsXGCD_eq` and defines `EncodedMumford`, `bbfAffineMumford`,
`bbfCantorNeg`, `bbfCantorAdd`, and `bbfCantorSMul` over any `BlackBoxField p Enc`,
together with exact simulation theorems against `affineMumford`, `cantorNeg`, and
`cantorAdd`.
-/

namespace Papers.arxiv_2611_22290

public section

open Polynomial

/-! ### Encoded Mumford Divisors & Cantor Arithmetic over `BlackBoxField` -/

/-- Encoded Mumford divisor `(u_enc, v_enc)` over `BlackBoxField p Enc`. -/
abbrev EncodedMumford (Enc : Type*) := List Enc × List Enc

/-- Encode a `ReducedMumford (ZMod p) f` divisor into `EncodedMumford Enc`. -/
@[expose] noncomputable def encodeMumford {p : ℕ} [Fact p.Prime] {Enc : Type*}
    (bbf : BlackBoxField p Enc) {f : Polynomial (ZMod p)}
    (D : ReducedMumford (ZMod p) f) : EncodedMumford Enc :=
  (encodePoly bbf D.u, encodePoly bbf D.v)

lemma encodeMumford_injective {p : ℕ} [Fact p.Prime] {Enc : Type*}
    (bbf : BlackBoxField p Enc) {f : Polynomial (ZMod p)} :
    Function.Injective (encodeMumford bbf (f := f)) := by
  intro D₁ D₂ h
  have hu : D₁.u = D₂.u := encodePoly_injective bbf (congrArg Prod.fst h)
  have hv : D₁.v = D₂.v := encodePoly_injective bbf (congrArg Prod.snd h)
  cases D₁; cases D₂; simp_all

/-- Construct the encoded affine Mumford divisor `[(a', b) - ∞] = (X - a', b)`
directly from `s(a')` and `s(b)`. -/
def bbfAffineMumford {p : ℕ} [Fact p.Prime] {Enc : Type*} [DecidableEq Enc]
    (bbf : BlackBoxField p Enc) (enc_a' enc_b : Enc) : EncodedMumford Enc :=
  (polyOpsTrim (bbfFieldOps bbf) [bbf.subOp bbf.zeroEnc enc_a', bbf.oneEnc],
   polyOpsTrim (bbfFieldOps bbf) [enc_b])

lemma bbfAffineMumford_spec {p : ℕ} [Fact p.Prime] {Enc : Type*} [DecidableEq Enc]
    (bbf : BlackBoxField p Enc) (f : Polynomial (ZMod p)) (a' b : ZMod p)
    (hb : b ^ 2 = f.eval a') :
    bbfAffineMumford bbf (bbf.encode a') (bbf.encode b) =
      encodeMumford bbf (affineMumford f a' b hb) := by
  rw [bbfAffineMumford, encodeMumford]
  have hu_list : [bbf.subOp bbf.zeroEnc (bbf.encode a'), bbf.oneEnc] =
      ([-a', 1] : List (ZMod p)).map bbf.encode := by
    simp [bbf.zero_spec, bbf.one_spec, bbf.sub_spec]
  have hv_list : [bbf.encode b] = ([b] : List (ZMod p)).map bbf.encode := rfl
  rw [hu_list, hv_list, polyOpsTrim_map, polyOpsTrim_map]
  simp only [encodePoly_eq, affineMumford_u, affineMumford_v,
    polyOpsTrim_X_sub_C, polyOpsTrim_singleton]

/-- Encoded Mumford negation: `-(u, v) = (u, -v)`. -/
@[expose] def bbfCantorNeg {p : ℕ} [Fact p.Prime] {Enc : Type*} [DecidableEq Enc]
    (bbf : BlackBoxField p Enc) (D : EncodedMumford Enc) : EncodedMumford Enc :=
  (D.1, polyOpsSub (bbfFieldOps bbf) [] D.2)

lemma bbfCantorNeg_spec {p : ℕ} [Fact p.Prime] {Enc : Type*} [DecidableEq Enc]
    (bbf : BlackBoxField p Enc) (f : Polynomial (ZMod p))
    (D : ReducedMumford (ZMod p) f) :
    bbfCantorNeg bbf (encodeMumford bbf D) = encodeMumford bbf (cantorNeg f D) := by
  simp only [bbfCantorNeg, encodeMumford, cantorNeg_u, cantorNeg_v, encodePoly_eq]
  congr 1
  have hnil : ([] : List Enc) = ([] : List (ZMod p)).map bbf.encode := rfl
  rw [hnil, polyOpsSub_map, ← (polyToList_eq_nil_iff (0 : Polynomial (ZMod p))).mpr rfl,
    polyOpsSub_eq, zero_sub]

/-- Encoded Cantor addition on `EncodedMumford Enc` using only `BlackBoxField` operations
and equality comparisons on `Enc`. -/
@[expose] def bbfCantorAdd {p : ℕ} [Fact p.Prime] {Enc : Type*} [DecidableEq Enc]
    (bbf : BlackBoxField p Enc) (f_enc : List Enc) (D₁ D₂ : EncodedMumford Enc) :
    EncodedMumford Enc :=
  let ops := bbfFieldOps bbf
  if D₁.1 == [bbf.oneEnc] then D₂
  else if D₂.1 == [bbf.oneEnc] then D₁
  else
    let res₁ := polyOpsXGCD ops D₁.1 D₂.1
    let res₂ := polyOpsXGCD ops res₁.1 (polyOpsAdd ops D₁.2 D₂.2)
    let s₁ := polyOpsMul ops res₂.2.1 res₁.2.1
    let s₂ := polyOpsMul ops res₂.2.1 res₁.2.2
    let s₃ := res₂.2.2
    let u₀ := (polyOpsDivMod ops (polyOpsMul ops D₁.1 D₂.1) (polyOpsMul ops res₂.1 res₂.1)).1
    let num := polyOpsAdd ops
      (polyOpsAdd ops (polyOpsMul ops (polyOpsMul ops s₁ D₁.1) D₂.2)
        (polyOpsMul ops (polyOpsMul ops s₂ D₂.1) D₁.2))
      (polyOpsMul ops s₃ (polyOpsAdd ops (polyOpsMul ops D₁.2 D₂.2) f_enc))
    let V := (polyOpsDivMod ops num res₂.1).1
    let u := polyOpsMonic ops u₀
    let v := (polyOpsDivMod ops V u).2
    if u.length ≤ 3 then (u, v)
    else
      let fSubV2 := polyOpsSub ops f_enc (polyOpsMul ops v v)
      let u' := polyOpsMonic ops (polyOpsDivMod ops fSubV2 u).1
      let v' := (polyOpsDivMod ops (polyOpsSub ops [] v) u').2
      (u', v')

lemma bbfCantorAdd_spec {p : ℕ} [Fact p.Prime] {Enc : Type*} [DecidableEq Enc]
    (bbf : BlackBoxField p Enc) (f : Polynomial (ZMod p)) (hf_deg : f.natDegree = 5)
    (D₁ D₂ : ReducedMumford (ZMod p) f) :
    bbfCantorAdd bbf (encodePoly bbf f) (encodeMumford bbf D₁) (encodeMumford bbf D₂) =
      encodeMumford bbf (cantorAdd f hf_deg D₁ D₂) := by
  rw [bbfCantorAdd]
  have hpair : encodeMumford bbf (cantorAdd f hf_deg D₁ D₂) =
      (encodePoly bbf (cantorAdd f hf_deg D₁ D₂).u,
       encodePoly bbf (cantorAdd f hf_deg D₁ D₂).v) := rfl
  rw [hpair]
  have hcantor := cantorAdd_pair_eq f hf_deg D₁ D₂
  dsimp only [] at hcantor
  have hcu := congrArg Prod.fst hcantor
  have hcv := congrArg Prod.snd hcantor
  dsimp only at hcu hcv
  have hone : ([bbf.oneEnc] : List Enc) =
      (polyToList (1 : Polynomial (ZMod p))).map bbf.encode := by
    rw [← C_1, polyToList_C_ne_zero (one_ne_zero : (1 : ZMod p) ≠ 0),
      List.map_singleton, bbf.one_spec]
  have heq1 : ((encodeMumford bbf D₁).1 == [bbf.oneEnc]) = decide (D₁.u = 1) := by
    rw [encodeMumford, encodePoly_eq, hone]
    by_cases h1 : D₁.u = 1
    · simp [h1]
    · have hne : (polyToList D₁.u).map bbf.encode ≠
          (polyToList (1 : Polynomial (ZMod p))).map bbf.encode := by
        intro heq
        have heq' := List.map_injective_iff.mpr bbf.encode.injective heq
        have hpoly := congrArg listToPoly heq'
        rw [listToPoly_polyToList, listToPoly_polyToList] at hpoly
        exact h1 hpoly
      simp [beq_false_of_ne hne, h1]
  have heq2 : ((encodeMumford bbf D₂).1 == [bbf.oneEnc]) = decide (D₂.u = 1) := by
    rw [encodeMumford, encodePoly_eq, hone]
    by_cases h2 : D₂.u = 1
    · simp [h2]
    · have hne : (polyToList D₂.u).map bbf.encode ≠
          (polyToList (1 : Polynomial (ZMod p))).map bbf.encode := by
        intro heq
        have heq' := List.map_injective_iff.mpr bbf.encode.injective heq
        have hpoly := congrArg listToPoly heq'
        rw [listToPoly_polyToList, listToPoly_polyToList] at hpoly
        exact h2 hpoly
      simp [beq_false_of_ne hne, h2]
  by_cases hu₁ : D₁.u = 1
  · have h1' : ((encodeMumford bbf D₁).1 == [bbf.oneEnc]) = true := by simp [heq1, hu₁]
    simp only [h1', ↓reduceIte]
    simp [encodeMumford, hcu, hcv, hu₁]
  · have h1' : ((encodeMumford bbf D₁).1 == [bbf.oneEnc]) = false := by simp [heq1, hu₁]
    simp only [h1', Bool.false_eq_true, ↓reduceIte]
    by_cases hu₂ : D₂.u = 1
    · have h2' : ((encodeMumford bbf D₂).1 == [bbf.oneEnc]) = true := by simp [heq2, hu₂]
      simp only [h2', ↓reduceIte]
      simp [encodeMumford, hcu, hcv, hu₁, hu₂]
    · have h2' : ((encodeMumford bbf D₂).1 == [bbf.oneEnc]) = false := by simp [heq2, hu₂]
      simp only [h2', Bool.false_eq_true, ↓reduceIte]
      have hmum₁ : (encodeMumford bbf D₁).1 = encodePoly bbf D₁.u := rfl
      have hmum₁' : (encodeMumford bbf D₁).2 = encodePoly bbf D₁.v := rfl
      have hmum₂ : (encodeMumford bbf D₂).1 = encodePoly bbf D₂.u := rfl
      have hmum₂' : (encodeMumford bbf D₂).2 = encodePoly bbf D₂.v := rfl
      simp only [hmum₁, hmum₁', hmum₂, hmum₂']
      have hres1_map : polyOpsXGCD (bbfFieldOps bbf) (encodePoly bbf D₁.u) (encodePoly bbf D₂.u) =
          let res := polyXGCD D₁.u D₂.u
          (encodePoly bbf res.1, encodePoly bbf res.2.1, encodePoly bbf res.2.2) := by
        rw [encodePoly_eq, encodePoly_eq, polyOpsXGCD_map bbf _ _ (trimList_polyToList _)
          (trimList_polyToList _), polyOpsXGCD_eq]
        simp only [← encodePoly_eq]
      have hvsum_map : polyOpsAdd (bbfFieldOps bbf) (encodePoly bbf D₁.v) (encodePoly bbf D₂.v) =
          encodePoly bbf (D₁.v + D₂.v) := by
        rw [encodePoly_eq, encodePoly_eq, polyOpsAdd_map, polyOpsAdd_eq, ← encodePoly_eq]
      rw [hres1_map, hvsum_map]
      dsimp only []
      set res₁ := polyXGCD D₁.u D₂.u
      have hres2_map : polyOpsXGCD (bbfFieldOps bbf) (encodePoly bbf res₁.1)
          (encodePoly bbf (D₁.v + D₂.v)) =
          let res := polyXGCD res₁.1 (D₁.v + D₂.v)
          (encodePoly bbf res.1, encodePoly bbf res.2.1, encodePoly bbf res.2.2) := by
        rw [encodePoly_eq, encodePoly_eq, polyOpsXGCD_map bbf _ _ (trimList_polyToList _)
          (trimList_polyToList _), polyOpsXGCD_eq]
        simp only [← encodePoly_eq]
      rw [hres2_map]
      dsimp only []
      set res₂ := polyXGCD res₁.1 (D₁.v + D₂.v)
      have hd_ne : res₂.1 ≠ 0 := by
        have h1 := polyXGCD_spec D₁.u D₂.u
        have h2 := polyXGCD_spec res₁.1 (D₁.v + D₂.v)
        have hmon : res₂.1.Monic := h2.2.2.2 (Or.inl (h1.2.2.2 (Or.inl D₁.u_monic.ne_zero)).ne_zero)
        exact hmon.ne_zero
      have hd2_ne : res₂.1 * res₂.1 ≠ 0 := mul_ne_zero hd_ne hd_ne
      have hs1_map : polyOpsMul (bbfFieldOps bbf)
          (encodePoly bbf res₂.2.1) (encodePoly bbf res₁.2.1) =
          encodePoly bbf (res₂.2.1 * res₁.2.1) := by
        rw [encodePoly_eq, encodePoly_eq, polyOpsMul_map, polyOpsMul_eq, ← encodePoly_eq]
      have hs2_map : polyOpsMul (bbfFieldOps bbf)
          (encodePoly bbf res₂.2.1) (encodePoly bbf res₁.2.2) =
          encodePoly bbf (res₂.2.1 * res₁.2.2) := by
        rw [encodePoly_eq, encodePoly_eq, polyOpsMul_map, polyOpsMul_eq, ← encodePoly_eq]
      have hu0_map : (polyOpsDivMod (bbfFieldOps bbf)
          (polyOpsMul (bbfFieldOps bbf) (encodePoly bbf D₁.u) (encodePoly bbf D₂.u))
          (polyOpsMul (bbfFieldOps bbf) (encodePoly bbf res₂.1) (encodePoly bbf res₂.1))).1 =
          encodePoly bbf ((D₁.u * D₂.u) / (res₂.1 * res₂.1)) := by
        simp only [encodePoly_eq, polyOpsMul_map, polyOpsMul_eq]
        have hlast : (polyToList (res₂.1 * res₂.1)).getLast? ≠ some 0 := by
          intro h0
          exact trimList_head_ne 0 (polyToList (res₂.1 * res₂.1)) 0
            (by rw [trimList_polyToList, List.head?_reverse, h0]) rfl
        rw [polyOpsDivMod_map bbf _ _ hlast, polyOpsDivMod_eq _ _ hd2_ne]
      have hnum_map : polyOpsAdd (bbfFieldOps bbf)
          (polyOpsAdd (bbfFieldOps bbf)
            (polyOpsMul (bbfFieldOps bbf) (polyOpsMul (bbfFieldOps bbf)
              (polyOpsMul (bbfFieldOps bbf) (encodePoly bbf res₂.2.1) (encodePoly bbf res₁.2.1))
              (encodePoly bbf D₁.u)) (encodePoly bbf D₂.v))
            (polyOpsMul (bbfFieldOps bbf) (polyOpsMul (bbfFieldOps bbf)
              (polyOpsMul (bbfFieldOps bbf) (encodePoly bbf res₂.2.1) (encodePoly bbf res₁.2.2))
              (encodePoly bbf D₂.u)) (encodePoly bbf D₁.v)))
          (polyOpsMul (bbfFieldOps bbf) (encodePoly bbf res₂.2.2)
            (polyOpsAdd (bbfFieldOps bbf)
              (polyOpsMul (bbfFieldOps bbf) (encodePoly bbf D₁.v) (encodePoly bbf D₂.v))
              (encodePoly bbf f))) =
          encodePoly bbf (res₂.2.1 * res₁.2.1 * D₁.u * D₂.v +
            res₂.2.1 * res₁.2.2 * D₂.u * D₁.v + res₂.2.2 * (D₁.v * D₂.v + f)) := by
        simp only [encodePoly_eq, polyOpsMul_map, polyOpsMul_eq, polyOpsAdd_map, polyOpsAdd_eq]
      have hV_map : (polyOpsDivMod (bbfFieldOps bbf)
          (encodePoly bbf (res₂.2.1 * res₁.2.1 * D₁.u * D₂.v +
            res₂.2.1 * res₁.2.2 * D₂.u * D₁.v + res₂.2.2 * (D₁.v * D₂.v + f)))
          (encodePoly bbf res₂.1)).1 =
          encodePoly bbf ((res₂.2.1 * res₁.2.1 * D₁.u * D₂.v +
            res₂.2.1 * res₁.2.2 * D₂.u * D₁.v + res₂.2.2 * (D₁.v * D₂.v + f)) / res₂.1) := by
        have hlast : (polyToList res₂.1).getLast? ≠ some 0 := by
          intro h0
          exact trimList_head_ne 0 (polyToList res₂.1) 0
            (by rw [trimList_polyToList, List.head?_reverse, h0]) rfl
        rw [encodePoly_eq, encodePoly_eq, polyOpsDivMod_map bbf _ _ hlast,
          polyOpsDivMod_eq _ _ hd_ne]
        dsimp only []
        rw [← encodePoly_eq]
      set u₀ := (D₁.u * D₂.u) / (res₂.1 * res₂.1)
      set V := (res₂.2.1 * res₁.2.1 * D₁.u * D₂.v +
        res₂.2.1 * res₁.2.2 * D₂.u * D₁.v + res₂.2.2 * (D₁.v * D₂.v + f)) / res₂.1
      set u := monicPart u₀
      set v := V % u
      have hu_mon : u.Monic := by
        have h1 := polyXGCD_spec D₁.u D₂.u
        have h2 := polyXGCD_spec res₁.1 (D₁.v + D₂.v)
        have hd_u₁ : res₂.1 ∣ D₁.u := h2.2.1.trans h1.2.1
        have hd_u₂ : res₂.1 ∣ D₂.u := h2.2.1.trans h1.2.2.1
        have hu₀_mul : u₀ * (res₂.1 * res₂.1) = D₁.u * D₂.u := by
          obtain ⟨k, hk⟩ := mul_dvd_mul hd_u₁ hd_u₂
          dsimp only [u₀]
          rw [hk, mul_comm (res₂.1 * res₂.1) k, mul_div_cancel_right₀ k hd2_ne]
        have hu₀_ne : u₀ ≠ 0 := by
          intro h0; rw [h0, zero_mul] at hu₀_mul
          exact mul_ne_zero D₁.u_monic.ne_zero D₂.u_monic.ne_zero hu₀_mul.symm
        exact monicPart_monic hu₀_ne
      have hu_ne : u ≠ 0 := hu_mon.ne_zero
      have hu_map : polyOpsMonic (bbfFieldOps bbf) (encodePoly bbf u₀) = encodePoly bbf u := by
        have hlast : (polyToList u₀).getLast? ≠ some 0 := by
          intro h0
          exact trimList_head_ne 0 (polyToList u₀) 0
            (by rw [trimList_polyToList, List.head?_reverse, h0]) rfl
        rw [encodePoly_eq, polyOpsMonic_map bbf _ hlast, polyOpsMonic_eq, ← encodePoly_eq]
      have hv_map : (polyOpsDivMod (bbfFieldOps bbf) (encodePoly bbf V) (encodePoly bbf u)).2 =
          encodePoly bbf v := by
        have hlast : (polyToList u).getLast? ≠ some 0 := by
          intro h0
          exact trimList_head_ne 0 (polyToList u) 0
            (by rw [trimList_polyToList, List.head?_reverse, h0]) rfl
        rw [encodePoly_eq, encodePoly_eq, polyOpsDivMod_map bbf _ _ hlast,
          polyOpsDivMod_eq _ _ hu_ne]
        dsimp only []
        rw [← encodePoly_eq]
      rw [hu0_map, hnum_map, hV_map, hu_map, hv_map]
      have hlen_iff : (encodePoly bbf u).length ≤ 3 ↔ u.natDegree ≤ 2 := by
        rw [encodePoly_eq, List.length_map, polyToList_length_ne_zero hu_ne]; omega
      by_cases hdeg2 : u.natDegree ≤ 2
      · have hlen3 : (encodePoly bbf u).length ≤ 3 := hlen_iff.mpr hdeg2
        simp [hlen3, hcu, hcv, hu₁, hu₂, hdeg2, u, u₀, V, v, res₂, res₁]
      · have hlen3 : ¬(encodePoly bbf u).length ≤ 3 := mt hlen_iff.mp hdeg2
        simp only [hlen3, ↓reduceIte]
        have hfSubV2_map : polyOpsSub (bbfFieldOps bbf) (encodePoly bbf f)
            (polyOpsMul (bbfFieldOps bbf) (encodePoly bbf v) (encodePoly bbf v)) =
            encodePoly bbf (f - v ^ 2) := by
          rw [encodePoly_eq, encodePoly_eq, polyOpsMul_map, polyOpsMul_eq,
            polyOpsSub_map, polyOpsSub_eq, ← encodePoly_eq, sq]
        have hu'_map : polyOpsMonic (bbfFieldOps bbf)
            (polyOpsDivMod (bbfFieldOps bbf) (encodePoly bbf (f - v ^ 2)) (encodePoly bbf u)).1 =
            encodePoly bbf (monicPart ((f - v ^ 2) / u)) := by
          have hlast_u : (polyToList u).getLast? ≠ some 0 := by
            intro h0
            exact trimList_head_ne 0 (polyToList u) 0
              (by rw [trimList_polyToList, List.head?_reverse, h0]) rfl
          have hlast_div : (polyToList ((f - v ^ 2) / u)).getLast? ≠ some 0 := by
            intro h0
            exact trimList_head_ne 0 (polyToList ((f - v ^ 2) / u)) 0
              (by rw [trimList_polyToList, List.head?_reverse, h0]) rfl
          rw [encodePoly_eq, encodePoly_eq, polyOpsDivMod_map bbf _ _ hlast_u,
            polyOpsDivMod_eq _ _ hu_ne]
          dsimp only []
          rw [polyOpsMonic_map bbf _ hlast_div, polyOpsMonic_eq, ← encodePoly_eq]
        set u' := monicPart ((f - v ^ 2) / u)
        have hu'_ne : u' ≠ 0 := by
          have h2 : (cantorAdd f hf_deg D₁ D₂).u = u' := by
            have := congrArg Prod.fst hcantor
            simpa [hu₁, hu₂, hdeg2, u', u, u₀, V, v, res₂, res₁] using this
          rw [← h2]
          exact (cantorAdd f hf_deg D₁ D₂).u_monic.ne_zero
        have hv'_map : (polyOpsDivMod (bbfFieldOps bbf)
            (polyOpsSub (bbfFieldOps bbf) [] (encodePoly bbf v)) (encodePoly bbf u')).2 =
            encodePoly bbf ((-v) % u') := by
          have hnil : ([] : List Enc) = (polyToList (0 : Polynomial (ZMod p))).map bbf.encode := by
            simp [(polyToList_eq_nil_iff (0 : Polynomial (ZMod p))).mpr rfl]
          have hlast_u' : (polyToList u').getLast? ≠ some 0 := by
            intro h0
            exact trimList_head_ne 0 (polyToList u') 0
              (by rw [trimList_polyToList, List.head?_reverse, h0]) rfl
          rw [hnil, encodePoly_eq, polyOpsSub_map, polyOpsSub_eq, zero_sub, encodePoly_eq,
            polyOpsDivMod_map bbf _ _ hlast_u', polyOpsDivMod_eq _ _ hu'_ne]
          dsimp only []
          rw [← encodePoly_eq]
        rw [hfSubV2_map, hu'_map, hv'_map]
        simp [hcu, hcv, hu₁, hu₂, hdeg2, u', u, u₀, V, v, res₂, res₁]

/-- Scalar multiplication `n • D` on `EncodedMumford Enc` by binary double-and-add. -/
def bbfCantorSMul {p : ℕ} [Fact p.Prime] {Enc : Type*} [DecidableEq Enc]
    (bbf : BlackBoxField p Enc) (f_enc : List Enc) :
    ℕ → EncodedMumford Enc → EncodedMumford Enc
  | 0, _ => ([bbf.oneEnc], [])
  | n + 1, D =>
    let half := bbfCantorSMul bbf f_enc ((n + 1) / 2) D
    let dbl := bbfCantorAdd bbf f_enc half half
    if (n + 1) % 2 = 0 then dbl else bbfCantorAdd bbf f_enc dbl D
termination_by n _ => n

lemma bbfCantorSMul_spec {p : ℕ} [Fact p.Prime] {Enc : Type*} [DecidableEq Enc]
    (bbf : BlackBoxField p Enc) {f : Polynomial (ZMod p)} (hf_deg : f.natDegree = 5)
    {J : Type*} [AddCommGroup J]
    (toMumford : J ≃ ReducedMumford (ZMod p) f)
    (hzero : toMumford 0 = ReducedMumford.zero f)
    (hadd : ∀ x y : J, toMumford (x + y) = cantorAdd f hf_deg (toMumford x) (toMumford y))
    (n : ℕ) (D : J) :
    bbfCantorSMul bbf (encodePoly bbf f) n (encodeMumford bbf (toMumford D)) =
      encodeMumford bbf (toMumford (n • D)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | m
    · rw [bbfCantorSMul, zero_smul, hzero]
      simp only [encodeMumford, encodePoly_eq, ReducedMumford.zero_u, ReducedMumford.zero_v,
        bbf.one_spec, ← C_1, polyToList_C_ne_zero (one_ne_zero : (1 : ZMod p) ≠ 0),
        List.map_singleton, (polyToList_eq_nil_iff (0 : Polynomial (ZMod p))).mpr rfl,
        List.map_nil]
    · set k := m + 1
      have hhalf_lt : k / 2 < k := Nat.div_lt_self (Nat.succ_pos m) (by norm_num)
      have ih_half := ih (k / 2) hhalf_lt
      rw [bbfCantorSMul, ih_half]
      rw [bbfCantorAdd_spec bbf f hf_deg, ← hadd]
      split_ifs with heven
      · congr 2
        rw [← add_nsmul, show k / 2 + k / 2 = k by omega]
      · rw [bbfCantorAdd_spec bbf f hf_deg, ← hadd]
        congr 2
        rw [← add_nsmul, ← succ_nsmul, show k / 2 + k / 2 + 1 = k by omega]

end

end Papers.arxiv_2611_22290
