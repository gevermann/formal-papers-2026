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

public import Papers.arxiv_2611_22290.MumfordBBF

import Mathlib.Tactic.Ring

/-!
# Polynomial Arithmetic over Black-Box Fields
-/

namespace Papers.arxiv_2611_22290

public section

open Polynomial

/-! ### Part 3: Polynomial and Cantor Arithmetic in `BlackBoxField p Enc` -/

/-- Convert a little-endian coefficient list `[c₀, c₁, …]` to a `Polynomial`. -/
noncomputable def listToPoly {F : Type*} [Semiring F] (l : List F) : Polynomial F :=
  l.foldr (fun c acc ↦ C c + X * acc) 0

@[simp]
lemma listToPoly_nil {F : Type*} [Semiring F] : listToPoly ([] : List F) = 0 := by
  simp [listToPoly]

@[simp]
lemma listToPoly_cons {F : Type*} [Semiring F] (c : F) (cs : List F) :
    listToPoly (c :: cs) = C c + X * listToPoly cs := by
  simp [listToPoly]

lemma listToPoly_coeff {F : Type*} [Semiring F] (l : List F) (i : ℕ) :
    (listToPoly l).coeff i = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp
  | cons c cs ih =>
    rcases i with _ | j
    · simp [coeff_C]
    · simp [coeff_X_mul, ih]

/-- Trim trailing `z` elements from a list. -/
@[expose] def trimList {α : Type*} [DecidableEq α] (z : α) (l : List α) : List α :=
  (l.reverse.dropWhile (· == z)).reverse

lemma trimList_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) (z : α) (l : List α) :
    trimList (f z) (l.map f) = (trimList z l).map f := by
  simp only [trimList, List.map_reverse]
  congr 1
  suffices h : ∀ r : List α,
      (r.map f).dropWhile (· == f z) = (r.dropWhile (· == z)).map f by
    rw [← List.map_reverse]; exact h l.reverse
  intro r
  induction r with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.dropWhile_cons]
    have hbeq : (f x == f z) = (x == z) := by
      by_cases h : x = z
      · subst h; simp
      · simp [beq_false_of_ne h, beq_false_of_ne (fun hfx ↦ h (f.injective hfx))]
    rw [hbeq]
    split_ifs <;> simp [ih]

private lemma listToPoly_dropWhile_zero {F : Type*} [Semiring F] [DecidableEq F]
    (l : List F) :
    listToPoly (l.reverse.dropWhile (· == 0)).reverse = listToPoly l := by
  suffices h : ∀ r : List F, listToPoly (r.dropWhile (· == 0)).reverse = listToPoly r.reverse by
    exact h l.reverse |>.trans (by simp)
  intro r
  induction r with
  | nil => rfl
  | cons x xs ih =>
    rw [List.dropWhile_cons]
    by_cases hx : x = 0
    · subst hx
      simp only [beq_self_eq_true, ↓reduceIte, ih, List.reverse_cons]
      clear ih
      induction xs.reverse with
      | nil => simp
      | cons y ys ihy => simp [ihy]
    · simp [beq_false_of_ne hx]

lemma listToPoly_trimList {F : Type*} [Semiring F] [DecidableEq F] (l : List F) :
    listToPoly (trimList 0 l) = listToPoly l :=
  listToPoly_dropWhile_zero l

/-- Canonical little-endian coefficient list of a polynomial (no trailing zeros). -/
noncomputable def polyToList {F : Type*} [Semiring F] [DecidableEq F]
    (P : Polynomial F) : List F :=
  if P = 0 then [] else (List.range (P.natDegree + 1)).map (fun i ↦ P.coeff i)

private lemma dropWhile_eq_self_of_head_ne {α : Type*} [DecidableEq α] (z : α)
    (l : List α) (h : ∀ x, l.head? = some x → x ≠ z) :
    l.dropWhile (· == z) = l := by
  rcases l with _ | ⟨x, xs⟩
  · rfl
  · have hx : x ≠ z := h x rfl
    simp [beq_false_of_ne hx]

lemma trimList_polyToList {F : Type*} [Semiring F] [DecidableEq F] (P : Polynomial F) :
    trimList 0 (polyToList P) = polyToList P := by
  rw [polyToList]
  by_cases hP : P = 0
  · simp [hP, trimList]
  · simp only [hP, ↓reduceIte, trimList]
    have hhead : ∀ x, ((List.range (P.natDegree + 1)).map (fun i ↦ P.coeff i)).reverse.head? =
        some x → x ≠ 0 := by
      intro x hx
      rw [← List.getLast?_reverse, List.reverse_reverse,
        List.getLast?_eq_some_getLast (by simp)] at hx
      have hlast : ((List.range (P.natDegree + 1)).map (fun i ↦ P.coeff i)).getLast
          (by simp) = P.coeff P.natDegree := by
        rw [List.getLast_map, List.getLast_range]
        simp
      rw [← Option.some.inj hx, hlast]
      exact leadingCoeff_ne_zero.mpr hP
    rw [dropWhile_eq_self_of_head_ne 0 _ hhead, List.reverse_reverse]

lemma trimList_head_ne {α : Type*} [DecidableEq α] (z : α) (l : List α) :
    ∀ x, (trimList z l).reverse.head? = some x → x ≠ z := by
  intro x hx
  simp only [trimList, List.reverse_reverse] at hx
  have h := List.head?_dropWhile_not (p := (· == z)) (l := l.reverse)
  rw [hx] at h
  intro hxz
  simp [hxz] at h

lemma trimList_idem {α : Type*} [DecidableEq α] (z : α) (l : List α) :
    trimList z (trimList z l) = trimList z l := by
  have hhead : ∀ x, (l.reverse.dropWhile (· == z)).head? = some x → x ≠ z := by
    simpa [trimList] using trimList_head_ne z l
  conv_lhs => simp only [trimList, List.reverse_reverse]
  rw [dropWhile_eq_self_of_head_ne z _ hhead]
  rfl

lemma eq_polyToList_of_trim {F : Type*} [Semiring F] [DecidableEq F]
    (l : List F) (hl : trimList 0 l = l) :
    l = polyToList (listToPoly l) := by
  have hhead : ∀ x, l.reverse.head? = some x → x ≠ 0 := by
    intro x hx; rw [← hl] at hx; exact trimList_head_ne 0 l x hx
  by_cases hl0 : l = []
  · subst hl0; simp [polyToList]
  · have hlast_ne : l.getLast hl0 ≠ 0 := by
      apply hhead
      rw [List.head?_reverse, List.getLast?_eq_some_getLast hl0]
    have hP_ne : listToPoly l ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : Polynomial F ↦ p.coeff (l.length - 1)) h0
      rw [listToPoly_coeff, coeff_zero, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (Nat.sub_lt (List.length_pos_of_ne_nil hl0) zero_lt_one),
        Option.getD_some, ← List.getLast_eq_getElem hl0] at hc
      exact hlast_ne hc
    have hdeg : (listToPoly l).natDegree = l.length - 1 := by
      apply le_antisymm
      · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
        rw [listToPoly_coeff, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega), Option.getD_none]
      · refine le_natDegree_of_ne_zero ?_
        rw [listToPoly_coeff, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (Nat.sub_lt (List.length_pos_of_ne_nil hl0) zero_lt_one),
          Option.getD_some, ← List.getLast_eq_getElem hl0]
        exact hlast_ne
    simp only [polyToList, hP_ne, ↓reduceIte, hdeg,
      show l.length - 1 + 1 = l.length from Nat.sub_add_cancel
        (List.length_pos_of_ne_nil hl0)]
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
    simp only [List.getElem_map, List.getElem_range]
    rw [listToPoly_coeff, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi1, Option.getD_some]

/-- Encode a polynomial `P : Polynomial (ZMod p)` into a canonical `List Enc`. -/
noncomputable def encodePoly {p : ℕ} [Fact p.Prime] {Enc : Type*}
    (bbf : BlackBoxField p Enc) (P : Polynomial (ZMod p)) : List Enc :=
  (polyToList P).map bbf.encode

lemma encodePoly_eq {p : ℕ} [Fact p.Prime] {Enc : Type*}
    (bbf : BlackBoxField p Enc) (P : Polynomial (ZMod p)) :
    encodePoly bbf P = (polyToList P).map bbf.encode := by rfl

lemma encodePoly_injective {p : ℕ} [Fact p.Prime] {Enc : Type*}
    (bbf : BlackBoxField p Enc) : Function.Injective (encodePoly bbf) := by
  intro P Q hPQ
  have hlist : polyToList P = polyToList Q :=
    List.map_injective_iff.mpr bbf.encode.injective hPQ
  have hrec : ∀ R : Polynomial (ZMod p), listToPoly (polyToList R) = R := by
    intro R
    ext i
    rw [listToPoly_coeff, polyToList]
    split_ifs with hR0
    · subst hR0; simp
    · by_cases hi : i < R.natDegree + 1
      · simp [List.getD_eq_getElem?_getD, hi]
      · have hlen : (List.range (R.natDegree + 1)).length ≤ i := by simp; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none hlen]
        exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
  rw [← hrec P, ← hrec Q, hlist]

/-- Horner evaluation of an encoded polynomial `l : List Enc` at `x : Enc`. -/
def bbfEvalPoly {p : ℕ} [Fact p.Prime] {Enc : Type*} (bbf : BlackBoxField p Enc)
    (l : List Enc) (x : Enc) : Enc :=
  l.foldr (fun c acc ↦ bbf.addOp c (bbf.mulOp x acc)) bbf.zeroEnc

lemma bbfEvalPoly_spec {p : ℕ} [Fact p.Prime] {Enc : Type*} (bbf : BlackBoxField p Enc)
    (P : Polynomial (ZMod p)) (a : ZMod p) :
    bbfEvalPoly bbf (encodePoly bbf P) (bbf.encode a) = bbf.encode (P.eval a) := by
  have hfold : ∀ l : List (ZMod p),
      bbfEvalPoly bbf (l.map bbf.encode) (bbf.encode a) =
        bbf.encode ((listToPoly l).eval a) := by
    intro l
    induction l with
    | nil => simp [bbfEvalPoly, bbf.zero_spec]
    | cons c cs ih =>
      simp only [List.map_cons, bbfEvalPoly, List.foldr_cons] at ih ⊢
      rw [ih, bbf.mul_spec, bbf.add_spec]
      simp [eval_add, eval_C, eval_mul, eval_X]
  have hP : listToPoly (polyToList P) = P := by
    ext i
    rw [listToPoly_coeff, polyToList]
    split_ifs with hP0
    · subst hP0; simp
    · by_cases hi : i < P.natDegree + 1
      · simp [List.getD_eq_getElem?_getD, hi]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
        exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
  rw [encodePoly, hfold, hP]

/-! #### Field-Ops Parameterized Polynomial Arithmetic -/

/-- Abstract field operations for running identical polynomial programs over `ZMod p`
or `BlackBoxField p Enc`. -/
structure FieldOps (α : Type*) where
  /-- Additive identity. -/
  zero : α
  /-- Multiplicative identity. -/
  one : α
  /-- Field addition. -/
  add : α → α → α
  /-- Field subtraction. -/
  sub : α → α → α
  /-- Field multiplication. -/
  mul : α → α → α
  /-- Field inversion (totalized at `0`). -/
  inv : α → α

/-- Concrete `FieldOps` instance on `ZMod p`. -/
@[expose] def zmodFieldOps (p : ℕ) [Fact p.Prime] : FieldOps (ZMod p) where
  zero := 0
  one := 1
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  inv := (·⁻¹)

/-- `FieldOps` instance induced by a `BlackBoxField p Enc`. -/
@[expose] def bbfFieldOps {p : ℕ} [Fact p.Prime] {Enc : Type*} (bbf : BlackBoxField p Enc) :
    FieldOps Enc where
  zero := bbf.zeroEnc
  one := bbf.oneEnc
  add := bbf.addOp
  sub := bbf.subOp
  mul := bbf.mulOp
  inv := bbf.invOp

/-- Trim trailing `ops.zero` coefficients from a little-endian polynomial list. -/
@[expose] def polyOpsTrim {α : Type*} [DecidableEq α] (ops : FieldOps α) (l : List α) : List α :=
  trimList ops.zero l

/-- Raw coefficient-wise addition of two polynomial lists without trimming. -/
@[expose] def polyOpsAddRaw {α : Type*} (ops : FieldOps α) : List α → List α → List α
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => ops.add x y :: polyOpsAddRaw ops xs ys

/-- Trimmed addition of two polynomial lists using `ops`. -/
@[expose] def polyOpsAdd {α : Type*} [DecidableEq α] (ops : FieldOps α) (xs ys : List α) :
    List α :=
  polyOpsTrim ops (polyOpsAddRaw ops xs ys)

/-- Scalar multiplication of a polynomial list by `c` using `ops`. -/
@[expose] def polyOpsScale {α : Type*} [DecidableEq α] (ops : FieldOps α) (c : α) (xs : List α) :
    List α :=
  if c == ops.zero then [] else polyOpsTrim ops (xs.map (ops.mul c))

/-- Raw coefficient-wise subtraction of two polynomial lists without trimming. -/
@[expose] def polyOpsSubRaw {α : Type*} (ops : FieldOps α) : List α → List α → List α
  | [], ys => ys.map (ops.sub ops.zero)
  | xs, [] => xs
  | x :: xs, y :: ys => ops.sub x y :: polyOpsSubRaw ops xs ys

/-- Trimmed subtraction of two polynomial lists using `ops`. -/
@[expose] def polyOpsSub {α : Type*} [DecidableEq α] (ops : FieldOps α) (xs ys : List α) :
    List α :=
  polyOpsTrim ops (polyOpsSubRaw ops xs ys)

/-- Trimmed multiplication of two polynomial lists using `ops`. -/
@[expose] def polyOpsMul {α : Type*} [DecidableEq α] (ops : FieldOps α) : List α → List α → List α
  | [], _ => []
  | x :: xs, ys =>
    polyOpsAdd ops (polyOpsScale ops x ys) (ops.zero :: polyOpsMul ops xs ys)

/-- Normalize a nonzero polynomial list to be monic using `ops`. -/
@[expose] def polyOpsMonic {α : Type*} [DecidableEq α] (ops : FieldOps α) (xs : List α) :
    List α :=
  match xs.getLast? with
  | none => []
  | some lc => polyOpsScale ops (ops.inv lc) xs

/-- Fuel-bounded polynomial long division step returning `(quotient, remainder)`. -/
@[expose] def polyOpsDivStep {α : Type*} [DecidableEq α] (ops : FieldOps α)
    (a b : List α) : ℕ → List α × List α
  | 0 => ([], a)
  | fuel + 1 =>
    if a.length < b.length then ([], a)
    else
      match a.getLast?, b.getLast? with
      | some lca, some lcb =>
        let c := ops.mul lca (ops.inv lcb)
        let shift := a.length - b.length
        let term := List.replicate shift ops.zero ++ polyOpsScale ops c b
        let a' := polyOpsSub ops a term
        let recRes := polyOpsDivStep ops a' b fuel
        (polyOpsAdd ops (List.replicate shift ops.zero ++ [c]) recRes.1, recRes.2)
      | _, _ => ([], a)

/-- Polynomial division with remainder `(a / b, a % b)` over `ops`. -/
@[expose] def polyOpsDivMod {α : Type*} [DecidableEq α] (ops : FieldOps α) (a b : List α) :
    List α × List α :=
  if b.isEmpty then ([], a) else polyOpsDivStep ops a b a.length

/-- Fuel-bounded extended Euclidean algorithm step returning `(gcd, s, t)`. -/
@[expose] def polyOpsXGCDStep {α : Type*} [DecidableEq α] (ops : FieldOps α)
    (a b : List α) : ℕ → List α × List α × List α
  | 0 => ([], [], [])
  | fuel + 1 =>
    if b.isEmpty then
      match a.getLast? with
      | none => ([], [], [])
      | some lca =>
        let invLc := ops.inv lca
        (polyOpsScale ops invLc a, polyOpsTrim ops [invLc], [])
    else
      let qr := polyOpsDivMod ops a b
      let recRes := polyOpsXGCDStep ops b qr.2 fuel
      (recRes.1, recRes.2.2, polyOpsSub ops recRes.2.1 (polyOpsMul ops qr.1 recRes.2.2))

/-- Extended Euclidean algorithm on polynomial lists returning `(gcd, s, t)`. -/
@[expose] def polyOpsXGCD {α : Type*} [DecidableEq α] (ops : FieldOps α) (a b : List α) :
    List α × List α × List α :=
  polyOpsXGCDStep ops a b (b.length + 1)

/-! #### Parametricity: `bbfFieldOps` commutes with `List.map bbf.encode` -/

lemma polyOpsTrim_map {p : ℕ} [Fact p.Prime] {Enc : Type*} [DecidableEq Enc]
    (bbf : BlackBoxField p Enc) (l : List (ZMod p)) :
    polyOpsTrim (bbfFieldOps bbf) (l.map bbf.encode) =
      (polyOpsTrim (zmodFieldOps p) l).map bbf.encode := by
  simp only [polyOpsTrim, bbfFieldOps, zmodFieldOps, bbf.zero_spec]
  exact trimList_map bbf.encode 0 l

lemma polyOpsAdd_map {p : ℕ} [Fact p.Prime] {Enc : Type*} [DecidableEq Enc]
    (bbf : BlackBoxField p Enc) (xs ys : List (ZMod p)) :
    polyOpsAdd (bbfFieldOps bbf) (xs.map bbf.encode) (ys.map bbf.encode) =
      (polyOpsAdd (zmodFieldOps p) xs ys).map bbf.encode := by
  have hraw : ∀ xs ys : List (ZMod p),
      polyOpsAddRaw (bbfFieldOps bbf) (xs.map bbf.encode) (ys.map bbf.encode) =
        (polyOpsAddRaw (zmodFieldOps p) xs ys).map bbf.encode := by
    intro xs
    induction xs with
    | nil => intro ys; simp [polyOpsAddRaw]
    | cons x xs ih =>
      intro ys
      rcases ys with _ | ⟨y, ys⟩
      · simp [polyOpsAddRaw]
      · simp only [List.map_cons, polyOpsAddRaw]
        congr 1
        · exact bbf.add_spec x y
        · exact ih ys
  simp only [polyOpsAdd, hraw, polyOpsTrim_map]

lemma polyOpsSub_map {p : ℕ} [Fact p.Prime] {Enc : Type*} [DecidableEq Enc]
    (bbf : BlackBoxField p Enc) (xs ys : List (ZMod p)) :
    polyOpsSub (bbfFieldOps bbf) (xs.map bbf.encode) (ys.map bbf.encode) =
      (polyOpsSub (zmodFieldOps p) xs ys).map bbf.encode := by
  have hraw : ∀ xs ys : List (ZMod p),
      polyOpsSubRaw (bbfFieldOps bbf) (xs.map bbf.encode) (ys.map bbf.encode) =
        (polyOpsSubRaw (zmodFieldOps p) xs ys).map bbf.encode := by
    intro xs
    induction xs with
    | nil =>
      intro ys
      simp [polyOpsSubRaw, bbfFieldOps, zmodFieldOps, bbf.zero_spec, bbf.sub_spec]
    | cons x xs ih =>
      intro ys
      rcases ys with _ | ⟨y, ys⟩
      · simp [polyOpsSubRaw]
      · simp only [List.map_cons, polyOpsSubRaw]
        congr 1
        · exact bbf.sub_spec x y
        · exact ih ys
  simp only [polyOpsSub, hraw, polyOpsTrim_map]

lemma polyOpsScale_map {p : ℕ} [Fact p.Prime] {Enc : Type*} [DecidableEq Enc]
    (bbf : BlackBoxField p Enc) (c : ZMod p) (xs : List (ZMod p)) :
    polyOpsScale (bbfFieldOps bbf) (bbf.encode c) (xs.map bbf.encode) =
      (polyOpsScale (zmodFieldOps p) c xs).map bbf.encode := by
  simp only [polyOpsScale, bbfFieldOps, zmodFieldOps, bbf.zero_spec]
  by_cases hc : c = 0
  · subst hc; simp
  · have hne : (bbf.encode c == bbf.encode 0) = false :=
      beq_eq_false_iff_ne.mpr (fun h ↦ hc (bbf.encode.injective h))
    simp only [hne, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne hc]
    rw [List.map_map]
    have hmul : (bbf.mulOp (bbf.encode c) ∘ bbf.encode) = (bbf.encode ∘ (c * ·)) := by
      ext x; simp [bbf.mul_spec]
    rw [hmul, ← List.map_map]
    exact trimList_map bbf.encode 0 _

lemma polyOpsMul_map {p : ℕ} [Fact p.Prime] {Enc : Type*} [DecidableEq Enc]
    (bbf : BlackBoxField p Enc) (xs ys : List (ZMod p)) :
    polyOpsMul (bbfFieldOps bbf) (xs.map bbf.encode) (ys.map bbf.encode) =
      (polyOpsMul (zmodFieldOps p) xs ys).map bbf.encode := by
  induction xs with
  | nil => simp [polyOpsMul]
  | cons x xs ih =>
    simp only [List.map_cons, polyOpsMul]
    rw [polyOpsScale_map, ih]
    have hzero : (bbfFieldOps bbf).zero = bbf.encode 0 := bbf.zero_spec
    rw [hzero]
    have hcons : (bbf.encode 0 :: List.map (⇑bbf.encode) (polyOpsMul (zmodFieldOps p) xs ys)) =
        List.map (⇑bbf.encode) (0 :: polyOpsMul (zmodFieldOps p) xs ys) := rfl
    rw [hcons, polyOpsAdd_map]
    rfl

private lemma getLast?_map {α β : Type*} (f : α → β) (l : List α) :
    (l.map f).getLast? = l.getLast?.map f := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rcases xs with _ | ⟨y, ys⟩
    · rfl
    · simpa using ih

lemma polyOpsMonic_map {p : ℕ} [Fact p.Prime] {Enc : Type*} [DecidableEq Enc]
    (bbf : BlackBoxField p Enc) (xs : List (ZMod p)) (hlast : xs.getLast? ≠ some 0) :
    polyOpsMonic (bbfFieldOps bbf) (xs.map bbf.encode) =
      (polyOpsMonic (zmodFieldOps p) xs).map bbf.encode := by
  simp only [polyOpsMonic, getLast?_map]
  rcases h : xs.getLast? with _ | lc
  · rfl
  · have hlc : lc ≠ 0 := fun h0 ↦ hlast (h0 ▸ h)
    simp only [Option.map_some, bbfFieldOps, zmodFieldOps, bbf.inv_spec lc hlc]
    exact polyOpsScale_map bbf lc⁻¹ xs

private lemma polyOpsDivStep_map {p : ℕ} [Fact p.Prime] {Enc : Type*} [DecidableEq Enc]
    (bbf : BlackBoxField p Enc) (fuel : ℕ) (a b : List (ZMod p))
    (hb_last : b.getLast? ≠ some 0) :
    polyOpsDivStep (bbfFieldOps bbf) (a.map bbf.encode) (b.map bbf.encode) fuel =
      let res := polyOpsDivStep (zmodFieldOps p) a b fuel
      (res.1.map bbf.encode, res.2.map bbf.encode) := by
  induction fuel generalizing a with
  | zero => simp [polyOpsDivStep]
  | succ fuel ih =>
    simp only [polyOpsDivStep, List.length_map, getLast?_map]
    split_ifs with hlt
    · rfl
    · rcases ha : a.getLast? with _ | lca
      · rfl
      · rcases hb : b.getLast? with _ | lcb
        · rfl
        · have hlcb : lcb ≠ 0 := fun h0 ↦ hb_last (h0 ▸ hb)
          have hinv : (bbfFieldOps bbf).inv (bbf.encode lcb) = bbf.encode lcb⁻¹ :=
            bbf.inv_spec lcb hlcb
          have hmul : (bbfFieldOps bbf).mul (bbf.encode lca) (bbf.encode lcb⁻¹) =
              bbf.encode (lca * lcb⁻¹) := bbf.mul_spec lca lcb⁻¹
          simp only [Option.map_some]
          rw [hinv, hmul]
          have hrep : List.replicate (a.length - b.length) (bbfFieldOps bbf).zero =
              (List.replicate (a.length - b.length) 0).map bbf.encode := by
            simp [bbfFieldOps, bbf.zero_spec, List.map_replicate]
          rw [hrep, polyOpsScale_map, ← List.map_append, polyOpsSub_map, ih]
          dsimp only []
          have hsing : [bbf.encode (lca * lcb⁻¹)] = [lca * lcb⁻¹].map bbf.encode := rfl
          rw [hsing, ← List.map_append, polyOpsAdd_map]
          rfl

lemma polyOpsDivMod_map {p : ℕ} [Fact p.Prime] {Enc : Type*} [DecidableEq Enc]
    (bbf : BlackBoxField p Enc) (a b : List (ZMod p)) (hb_last : b.getLast? ≠ some 0) :
    polyOpsDivMod (bbfFieldOps bbf) (a.map bbf.encode) (b.map bbf.encode) =
      let res := polyOpsDivMod (zmodFieldOps p) a b
      (res.1.map bbf.encode, res.2.map bbf.encode) := by
  simp only [polyOpsDivMod, List.isEmpty_map, List.length_map]
  split_ifs
  · rfl
  · exact polyOpsDivStep_map bbf a.length a b hb_last

lemma polyOpsDivStep_trim {p : ℕ} [Fact p.Prime] (fuel : ℕ) (a b : List (ZMod p))
    (ha : trimList 0 a = a) :
    let res := polyOpsDivStep (zmodFieldOps p) a b fuel
    trimList 0 res.1 = res.1 ∧ trimList 0 res.2 = res.2 := by
  induction fuel generalizing a with
  | zero => exact ⟨rfl, ha⟩
  | succ fuel ih =>
    simp only [polyOpsDivStep]
    split_ifs
    · exact ⟨rfl, ha⟩
    · rcases a.getLast? with _ | lca
      · exact ⟨rfl, ha⟩
      · rcases b.getLast? with _ | lcb
        · exact ⟨rfl, ha⟩
        · let term := List.replicate (a.length - b.length) (zmodFieldOps p).zero ++
              polyOpsScale (zmodFieldOps p) ((zmodFieldOps p).mul lca ((zmodFieldOps p).inv lcb)) b
          have ha' : trimList 0 (polyOpsSub (zmodFieldOps p) a term) =
              polyOpsSub (zmodFieldOps p) a term := by
            simp only [polyOpsSub, polyOpsTrim, zmodFieldOps]
            exact trimList_idem 0 _
          have hrec := ih _ ha'
          refine ⟨?_, hrec.2⟩
          simp only [polyOpsAdd, polyOpsTrim, zmodFieldOps]
          exact trimList_idem 0 _

private lemma polyOpsXGCDStep_map {p : ℕ} [Fact p.Prime] {Enc : Type*} [DecidableEq Enc]
    (bbf : BlackBoxField p Enc) (fuel : ℕ) (a b : List (ZMod p))
    (ha : trimList 0 a = a) (hb : trimList 0 b = b) :
    polyOpsXGCDStep (bbfFieldOps bbf) (a.map bbf.encode) (b.map bbf.encode) fuel =
      let res := polyOpsXGCDStep (zmodFieldOps p) a b fuel
      (res.1.map bbf.encode, res.2.1.map bbf.encode, res.2.2.map bbf.encode) := by
  induction fuel generalizing a b with
  | zero => simp [polyOpsXGCDStep]
  | succ fuel ih =>
    simp only [polyOpsXGCDStep, List.isEmpty_map]
    split_ifs with hb0
    · simp only [getLast?_map]
      rcases ha_last : a.getLast? with _ | lca
      · rfl
      · have hlca : lca ≠ 0 := trimList_head_ne 0 a lca (by
          have h1 : (trimList 0 a).reverse.head? = some lca := by
            rw [ha, List.head?_reverse, ha_last]
          exact h1)
        simp only [Option.map_some]
        have hinv : (bbfFieldOps bbf).inv (bbf.encode lca) = bbf.encode lca⁻¹ :=
          bbf.inv_spec lca hlca
        rw [hinv, polyOpsScale_map, ← List.map_singleton, polyOpsTrim_map]
        rfl
    · have hb_last : b.getLast? ≠ some 0 := by
        intro h0
        have h1 : (trimList 0 b).reverse.head? = some 0 := by
          rw [hb, List.head?_reverse, h0]
        exact trimList_head_ne 0 b 0 h1 rfl
      rw [polyOpsDivMod_map bbf a b hb_last]
      dsimp only []
      have hqr_trim : trimList 0 (polyOpsDivMod (zmodFieldOps p) a b).2 =
          (polyOpsDivMod (zmodFieldOps p) a b).2 := by
        simp only [polyOpsDivMod, hb0, Bool.false_eq_true, ↓reduceIte]
        exact (polyOpsDivStep_trim a.length a b ha).2
      rw [ih b (polyOpsDivMod (zmodFieldOps p) a b).2 hb hqr_trim]
      dsimp only []
      simp only [polyOpsMul_map, polyOpsSub_map]

lemma polyOpsXGCD_map {p : ℕ} [Fact p.Prime] {Enc : Type*} [DecidableEq Enc]
    (bbf : BlackBoxField p Enc) (a b : List (ZMod p))
    (ha : trimList 0 a = a) (hb : trimList 0 b = b) :
    polyOpsXGCD (bbfFieldOps bbf) (a.map bbf.encode) (b.map bbf.encode) =
      let res := polyOpsXGCD (zmodFieldOps p) a b
      (res.1.map bbf.encode, res.2.1.map bbf.encode, res.2.2.map bbf.encode) := by
  simp only [polyOpsXGCD, List.length_map]
  exact polyOpsXGCDStep_map bbf (b.length + 1) a b ha hb

/-! #### `listToPoly` Correctness for `zmodFieldOps p` -/

lemma listToPoly_polyToList {F : Type*} [Semiring F] [DecidableEq F] (P : Polynomial F) :
    listToPoly (polyToList P) = P := by
  ext i
  rw [listToPoly_coeff, polyToList]
  split_ifs with hP0
  · subst hP0; simp
  · by_cases hi : i < P.natDegree + 1
    · simp [List.getD_eq_getElem?_getD, hi]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
      exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

lemma polyToList_eq_nil_iff {F : Type*} [Semiring F] [DecidableEq F] (P : Polynomial F) :
    polyToList P = [] ↔ P = 0 := by
  constructor
  · intro h
    have h1 := listToPoly_polyToList P
    rw [h, listToPoly_nil] at h1
    exact h1.symm
  · intro h; simp [polyToList, h]

private lemma listToPoly_addRaw {p : ℕ} [Fact p.Prime] (xs ys : List (ZMod p)) :
    listToPoly (polyOpsAddRaw (zmodFieldOps p) xs ys) = listToPoly xs + listToPoly ys := by
  induction xs generalizing ys with
  | nil => simp [polyOpsAddRaw]
  | cons x xs ih =>
    rcases ys with _ | ⟨y, ys⟩
    · simp [polyOpsAddRaw]
    · simp only [polyOpsAddRaw, listToPoly_cons, ih ys]
      dsimp only [zmodFieldOps]
      rw [C_add]
      ring

lemma polyOpsTrim_zmod {p : ℕ} [Fact p.Prime] (l : List (ZMod p)) :
    polyOpsTrim (zmodFieldOps p) l = trimList 0 l := by rfl

lemma polyOpsAdd_eq {p : ℕ} [Fact p.Prime] (P Q : Polynomial (ZMod p)) :
    polyOpsAdd (zmodFieldOps p) (polyToList P) (polyToList Q) = polyToList (P + Q) := by
  rw [polyOpsAdd, polyOpsTrim_zmod, eq_polyToList_of_trim _ (trimList_idem 0 _),
    listToPoly_trimList, listToPoly_addRaw, listToPoly_polyToList, listToPoly_polyToList]

private lemma listToPoly_subRaw {p : ℕ} [Fact p.Prime] (xs ys : List (ZMod p)) :
    listToPoly (polyOpsSubRaw (zmodFieldOps p) xs ys) = listToPoly xs - listToPoly ys := by
  induction xs generalizing ys with
  | nil =>
    simp only [polyOpsSubRaw, listToPoly_nil, zero_sub]
    induction ys with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons, listToPoly_cons, ih]
      dsimp only [zmodFieldOps]
      rw [zero_sub, C_neg]
      ring
  | cons x xs ih =>
    rcases ys with _ | ⟨y, ys⟩
    · simp [polyOpsSubRaw]
    · simp only [polyOpsSubRaw, listToPoly_cons, ih ys]
      dsimp only [zmodFieldOps]
      rw [C_sub]
      ring

lemma polyOpsSub_eq {p : ℕ} [Fact p.Prime] (P Q : Polynomial (ZMod p)) :
    polyOpsSub (zmodFieldOps p) (polyToList P) (polyToList Q) = polyToList (P - Q) := by
  rw [polyOpsSub, polyOpsTrim_zmod, eq_polyToList_of_trim _ (trimList_idem 0 _),
    listToPoly_trimList, listToPoly_subRaw, listToPoly_polyToList, listToPoly_polyToList]

private lemma listToPoly_scale {p : ℕ} [Fact p.Prime] (c : ZMod p) (xs : List (ZMod p)) :
    listToPoly (polyOpsScale (zmodFieldOps p) c xs) = C c * listToPoly xs := by
  rw [polyOpsScale]
  by_cases hc : c = 0
  · subst hc; simp [zmodFieldOps]
  · have hne : (c == (zmodFieldOps p).zero) = false := beq_false_of_ne hc
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte, polyOpsTrim_zmod, listToPoly_trimList]
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, listToPoly_cons, ih]
      dsimp only [zmodFieldOps]
      rw [C_mul]
      ring

private lemma listToPoly_mul {p : ℕ} [Fact p.Prime] (xs ys : List (ZMod p)) :
    listToPoly (polyOpsMul (zmodFieldOps p) xs ys) = listToPoly xs * listToPoly ys := by
  induction xs with
  | nil => simp [polyOpsMul]
  | cons x xs ih =>
    rw [polyOpsMul, polyOpsAdd, polyOpsTrim_zmod, listToPoly_trimList,
      listToPoly_addRaw, listToPoly_scale, listToPoly_cons, ih]
    dsimp only [zmodFieldOps]
    simp only [listToPoly_cons, C_0, zero_add]
    ring

lemma polyOpsMul_eq {p : ℕ} [Fact p.Prime] (P Q : Polynomial (ZMod p)) :
    polyOpsMul (zmodFieldOps p) (polyToList P) (polyToList Q) = polyToList (P * Q) := by
  have htrim : trimList 0 (polyOpsMul (zmodFieldOps p) (polyToList P) (polyToList Q)) =
      polyOpsMul (zmodFieldOps p) (polyToList P) (polyToList Q) := by
    rcases h : polyToList P with _ | ⟨x, xs⟩
    · simp [polyOpsMul, trimList]
    · rw [polyOpsMul, polyOpsAdd, polyOpsTrim_zmod]
      exact trimList_idem 0 _
  rw [eq_polyToList_of_trim _ htrim, listToPoly_mul,
    listToPoly_polyToList, listToPoly_polyToList]

private lemma listToPoly_replicate_zero {p : ℕ} [Fact p.Prime] (n : ℕ) (xs : List (ZMod p)) :
    listToPoly (List.replicate n (0 : ZMod p) ++ xs) = X ^ n * listToPoly xs := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, listToPoly_cons, C_0, zero_add, ih,
      pow_succ']
    ring

private lemma natDegree_listToPoly_of_trim {F : Type*} [Semiring F] [DecidableEq F]
    (l : List F) (hl : trimList 0 l = l) (hl_ne : l ≠ []) :
    (listToPoly l).natDegree = l.length - 1 := by
  have hlast_ne : l.getLast hl_ne ≠ 0 := by
    apply trimList_head_ne 0 l
    rw [hl, List.head?_reverse, List.getLast?_eq_some_getLast hl_ne]
  apply le_antisymm
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
    rw [listToPoly_coeff, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega), Option.getD_none]
  · refine le_natDegree_of_ne_zero ?_
    rw [listToPoly_coeff, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (Nat.sub_lt (List.length_pos_of_ne_nil hl_ne) zero_lt_one),
      Option.getD_some, ← List.getLast_eq_getElem hl_ne]
    exact hlast_ne

private lemma listToPoly_ne_zero_of_trim {F : Type*} [Semiring F] [DecidableEq F]
    (l : List F) (hl : trimList 0 l = l) (hl_ne : l ≠ []) :
    listToPoly l ≠ 0 := by
  have hlast_ne : l.getLast hl_ne ≠ 0 := by
    apply trimList_head_ne 0 l
    rw [hl, List.head?_reverse, List.getLast?_eq_some_getLast hl_ne]
  intro h0
  have hc := congrArg (fun p : Polynomial F ↦ p.coeff (l.length - 1)) h0
  rw [listToPoly_coeff, coeff_zero, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (Nat.sub_lt (List.length_pos_of_ne_nil hl_ne) zero_lt_one),
    Option.getD_some, ← List.getLast_eq_getElem hl_ne] at hc
  exact hlast_ne hc

lemma polyToList_length_ne_zero {F : Type*} [Semiring F] [DecidableEq F]
    {P : Polynomial F} (hP : P ≠ 0) :
    (polyToList P).length = P.natDegree + 1 := by
  simp [polyToList, hP]

lemma polyOpsMonic_eq {p : ℕ} [Fact p.Prime] (P : Polynomial (ZMod p)) :
    polyOpsMonic (zmodFieldOps p) (polyToList P) = polyToList (monicPart P) := by
  by_cases hP : P = 0
  · subst hP; simp [polyOpsMonic, polyToList]
  · have hne : polyToList P ≠ [] := fun h ↦ hP ((polyToList_eq_nil_iff P).mp h)
    have hlast_eq : (polyToList P).getLast? = some P.leadingCoeff := by
      rw [List.getLast?_eq_some_getLast hne]
      congr 1
      simp only [polyToList, hP, ↓reduceIte, List.getLast_map, List.getLast_range]
      rfl
    rw [polyOpsMonic, hlast_eq]
    dsimp only []
    have htrim : trimList 0 (polyOpsScale (zmodFieldOps p) ((zmodFieldOps p).inv P.leadingCoeff)
        (polyToList P)) = polyOpsScale (zmodFieldOps p) ((zmodFieldOps p).inv P.leadingCoeff)
        (polyToList P) := by
      have hinv_ne : P.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hP)
      simp only [polyOpsScale, polyOpsTrim, zmodFieldOps, beq_false_of_ne hinv_ne,
        Bool.false_eq_true, ↓reduceIte]
      exact trimList_idem 0 _
    rw [eq_polyToList_of_trim _ htrim, listToPoly_scale, listToPoly_polyToList,
      monicPart_ne_zero hP, mul_comm]
    rfl

private lemma polyOpsDivStep_spec {p : ℕ} [Fact p.Prime] (b : List (ZMod p))
    (hb_trim : trimList 0 b = b) (hb_ne : b ≠ []) :
    ∀ (fuel : ℕ) (a : List (ZMod p)),
      trimList 0 a = a → a.length ≤ fuel →
      let res := polyOpsDivStep (zmodFieldOps p) a b fuel
      listToPoly a = listToPoly res.1 * listToPoly b + listToPoly res.2 ∧
      res.2.length < b.length := by
  intro fuel
  induction fuel with
  | zero =>
    intro a _ hlen
    have ha0 : a = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ha0
    simp [polyOpsDivStep, List.length_pos_of_ne_nil hb_ne]
  | succ fuel ih =>
    intro a ha_trim hlen
    rw [polyOpsDivStep]
    by_cases hlt : a.length < b.length
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      have ha_ne : a ≠ [] := by
        have := List.length_pos_of_ne_nil hb_ne
        intro h0; subst h0; rw [List.length_nil] at hlt; omega
      have ha_last : a.getLast? = some (a.getLast ha_ne) :=
        List.getLast?_eq_some_getLast ha_ne
      have hb_last : b.getLast? = some (b.getLast hb_ne) :=
        List.getLast?_eq_some_getLast hb_ne
      rw [ha_last, hb_last]
      dsimp only []
      set lca := a.getLast ha_ne
      set lcb := b.getLast hb_ne
      set c := lca * lcb⁻¹
      set shift := a.length - b.length
      set term := List.replicate shift (0 : ZMod p) ++ polyOpsScale (zmodFieldOps p) c b
      set a' := polyOpsSub (zmodFieldOps p) a term
      have ha'_trim : trimList 0 a' = a' := by
        simp only [a', polyOpsSub, polyOpsTrim, zmodFieldOps]
        exact trimList_idem 0 _
      have ha'_len : a'.length < a.length := by
        have ha_poly_ne : listToPoly a ≠ 0 := listToPoly_ne_zero_of_trim a ha_trim ha_ne
        have hb_poly_ne : listToPoly b ≠ 0 := listToPoly_ne_zero_of_trim b hb_trim hb_ne
        have ha_deg : (listToPoly a).natDegree = a.length - 1 :=
          natDegree_listToPoly_of_trim a ha_trim ha_ne
        have hb_deg : (listToPoly b).natDegree = b.length - 1 :=
          natDegree_listToPoly_of_trim b hb_trim hb_ne
        have ha'_poly : listToPoly a' = listToPoly a - C c * X ^ shift * listToPoly b := by
          dsimp only [a', term]
          rw [polyOpsSub, polyOpsTrim_zmod, listToPoly_trimList, listToPoly_subRaw,
            listToPoly_replicate_zero, listToPoly_scale]
          ring
        have hlcb_ne : lcb ≠ 0 := by
          apply trimList_head_ne 0 b
          rw [hb_trim, List.head?_reverse, hb_last]
        have hlca_eq : (listToPoly a).leadingCoeff = lca := by
          rw [leadingCoeff, ha_deg, listToPoly_coeff, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (Nat.sub_lt (List.length_pos_of_ne_nil ha_ne) zero_lt_one),
            Option.getD_some, ← List.getLast_eq_getElem ha_ne]
        have hlcb_eq : (listToPoly b).leadingCoeff = lcb := by
          rw [leadingCoeff, hb_deg, listToPoly_coeff, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (Nat.sub_lt (List.length_pos_of_ne_nil hb_ne) zero_lt_one),
            Option.getD_some, ← List.getLast_eq_getElem hb_ne]
        have htop : (listToPoly a').coeff (a.length - 1) = 0 := by
          rw [ha'_poly, coeff_sub]
          have hsh : shift + (listToPoly b).natDegree = a.length - 1 := by
            have := List.length_pos_of_ne_nil hb_ne; omega
          have hc_eq : (listToPoly a).coeff (listToPoly a).natDegree = lca := hlca_eq
          have hmul_c : (C c * X ^ shift * listToPoly b).coeff (a.length - 1) = lca := by
            rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
            have hle : shift ≤ a.length - 1 := by omega
            simp only [hle, ↓reduceIte, show a.length - 1 - shift = (listToPoly b).natDegree by
              omega]
            rw [← leadingCoeff, hlcb_eq]
            dsimp only [c]
            rw [mul_assoc, inv_mul_cancel₀ hlcb_ne, mul_one]
          rw [hmul_c, ← ha_deg, hc_eq, sub_self]
        by_cases ha'0 : a' = []
        · rw [ha'0, List.length_nil]
          exact List.length_pos_of_ne_nil ha_ne
        · have ha'_poly_ne : listToPoly a' ≠ 0 := listToPoly_ne_zero_of_trim a' ha'_trim ha'0
          have ha'_deg : (listToPoly a').natDegree = a'.length - 1 :=
            natDegree_listToPoly_of_trim a' ha'_trim ha'0
          have hle_deg : (listToPoly a').natDegree ≤ a.length - 1 := by
            rw [ha'_poly]
            refine (natDegree_sub_le _ _).trans (max_le (le_of_eq ha_deg) ?_)
            refine le_trans natDegree_mul_le ?_
            have h1 : (C c * X ^ shift).natDegree ≤ shift :=
              (natDegree_C_mul_le c (X ^ shift)).trans (by simp)
            have hsh' : shift + (listToPoly b).natDegree = a.length - 1 := by
              have := List.length_pos_of_ne_nil hb_ne; omega
            omega
          have hlt_deg : (listToPoly a').natDegree < a.length - 1 := by
            refine lt_of_le_of_ne hle_deg fun heq ↦ ?_
            have hlc := leadingCoeff_ne_zero.mpr ha'_poly_ne
            rw [leadingCoeff, heq] at hlc
            exact hlc htop
          have := List.length_pos_of_ne_nil ha'0
          omega
      obtain ⟨hrec_eq, hrec_lt⟩ := ih a' ha'_trim (by omega)
      refine ⟨?_, hrec_lt⟩
      rw [polyOpsAdd, polyOpsTrim_zmod, listToPoly_trimList, listToPoly_addRaw]
      have hzero : (zmodFieldOps p).zero = 0 := rfl
      have hmul : (zmodFieldOps p).mul lca ((zmodFieldOps p).inv lcb) = c := rfl
      rw [hzero, hmul, listToPoly_replicate_zero, listToPoly_cons, listToPoly_nil]
      have ha'_poly : listToPoly a' = listToPoly a - C c * X ^ shift * listToPoly b := by
        dsimp only [a', term]
        rw [polyOpsSub, polyOpsTrim_zmod, listToPoly_trimList, listToPoly_subRaw,
          listToPoly_replicate_zero, listToPoly_scale]
        ring
      simp only [mul_zero, add_zero] at *
      linear_combination hrec_eq - ha'_poly

lemma polyOpsDivMod_eq {p : ℕ} [Fact p.Prime] (P Q : Polynomial (ZMod p)) (hQ : Q ≠ 0) :
    polyOpsDivMod (zmodFieldOps p) (polyToList P) (polyToList Q) =
      (polyToList (P / Q), polyToList (P % Q)) := by
  have hb_ne : polyToList Q ≠ [] := fun h ↦ hQ ((polyToList_eq_nil_iff Q).mp h)
  have hdiv := polyOpsDivStep_spec (polyToList Q) (trimList_polyToList Q) hb_ne
    (polyToList P).length (polyToList P) (trimList_polyToList P) le_rfl
  set res := polyOpsDivStep (zmodFieldOps p) (polyToList P) (polyToList Q) (polyToList P).length
  have hres_trim := polyOpsDivStep_trim (polyToList P).length (polyToList P) (polyToList Q)
    (trimList_polyToList P)
  have heq : P = listToPoly res.1 * Q + listToPoly res.2 := by
    simpa [listToPoly_polyToList] using hdiv.1
  have hdeg_lt : (listToPoly res.2).degree < Q.degree := by
    by_cases hr0 : res.2 = []
    · simp only [hr0, listToPoly_nil, degree_zero]
      exact bot_lt_iff_ne_bot.mpr (degree_eq_bot.not.mpr hQ)
    · have hr_deg : (listToPoly res.2).natDegree = res.2.length - 1 :=
        natDegree_listToPoly_of_trim res.2 hres_trim.2 hr0
      have hQ_deg : Q.natDegree = (polyToList Q).length - 1 := by
        rw [polyToList_length_ne_zero hQ]; omega
      have hlt_nat : (listToPoly res.2).natDegree < Q.natDegree := by
        have := List.length_pos_of_ne_nil hr0
        have := hdiv.2
        omega
      exact degree_lt_degree hlt_nat
  have hq : listToPoly res.1 = P / Q := by
    by_contra hne
    have hdiff_ne : listToPoly res.1 - P / Q ≠ 0 := sub_ne_zero.mpr hne
    have hdiv_mod : (listToPoly res.1 - P / Q) * Q = P % Q - listToPoly res.2 := by
      have hm := EuclideanDomain.div_add_mod P Q
      rw [mul_comm] at hm
      linear_combination -heq - hm
    have hdeg_ge : Q.degree ≤ ((listToPoly res.1 - P / Q) * Q).degree := by
      rw [degree_mul]
      exact le_add_of_nonneg_left (zero_le_degree_iff.mpr hdiff_ne)
    have hdeg_lt2 : (P % Q - listToPoly res.2).degree < Q.degree :=
      lt_of_le_of_lt (degree_sub_le _ _) (max_lt (degree_mod_lt P hQ) hdeg_lt)
    rw [hdiv_mod] at hdeg_ge
    exact absurd (lt_of_le_of_lt hdeg_ge hdeg_lt2) (lt_irrefl _)
  have hr : listToPoly res.2 = P % Q := by
    have hm := EuclideanDomain.div_add_mod P Q
    rw [mul_comm] at hm
    rw [← hq] at hm
    linear_combination -heq - hm
  simp only [polyOpsDivMod, List.isEmpty_iff, hb_ne, ↓reduceIte]
  ext1
  · rw [eq_polyToList_of_trim res.1 hres_trim.1, hq]
  · rw [eq_polyToList_of_trim res.2 hres_trim.2, hr]

lemma polyToList_C_ne_zero {F : Type*} [Semiring F] [DecidableEq F]
    {c : F} (hc : c ≠ 0) : polyToList (C c) = [c] := by
  have hne : C c ≠ 0 := C_ne_zero.mpr hc
  simp [polyToList, hne]

lemma polyOpsTrim_X_sub_C {p : ℕ} [Fact p.Prime] (a' : ZMod p) :
    polyOpsTrim (zmodFieldOps p) [-a', 1] = polyToList (X - C a') := by
  rw [polyOpsTrim_zmod]
  have hX : listToPoly ([-a', 1] : List (ZMod p)) = X - C a' := by
    simp only [listToPoly_cons, listToPoly_nil, mul_zero, add_zero, C_1, mul_one, C_neg]
    ring
  have htrim : trimList 0 ([-a', 1] : List (ZMod p)) = [-a', 1] := by
    simp [trimList]
  rw [htrim, eq_polyToList_of_trim _ htrim, hX]

lemma polyOpsTrim_singleton {p : ℕ} [Fact p.Prime] (b : ZMod p) :
    polyOpsTrim (zmodFieldOps p) [b] = polyToList (C b) := by
  rw [polyOpsTrim_zmod]
  by_cases hb0 : b = 0
  · subst hb0; simp [trimList, (polyToList_eq_nil_iff (0 : Polynomial (ZMod p))).mpr rfl]
  · simp [trimList, beq_false_of_ne hb0, polyToList_C_ne_zero hb0]

private lemma polyOpsXGCDStep_eq {p : ℕ} [Fact p.Prime] :
    ∀ (fuel : ℕ) (P Q : Polynomial (ZMod p)),
      (polyToList Q).length + 1 ≤ fuel →
      polyOpsXGCDStep (zmodFieldOps p) (polyToList P) (polyToList Q) fuel =
        let res := polyXGCD P Q
        (polyToList res.1, polyToList res.2.1, polyToList res.2.2) := by
  intro fuel
  induction fuel with
  | zero => intro P Q hlen; omega
  | succ fuel ih =>
    intro P Q hlen
    rw [polyOpsXGCDStep]
    by_cases hQ : Q = 0
    · subst hQ
      rw [polyXGCD_zero]
      have hQ_nil : polyToList (0 : Polynomial (ZMod p)) = [] := (polyToList_eq_nil_iff 0).mpr rfl
      simp only [hQ_nil, List.isEmpty_nil, ↓reduceIte]
      by_cases hP : P = 0
      · subst hP
        simp [hQ_nil]
      · have hP_ne : polyToList P ≠ [] := fun h ↦ hP ((polyToList_eq_nil_iff P).mp h)
        have hlast_eq : (polyToList P).getLast? = some P.leadingCoeff := by
          rw [List.getLast?_eq_some_getLast hP_ne]
          congr 1
          simp only [polyToList, hP, ↓reduceIte, List.getLast_map, List.getLast_range]
          rfl
        rw [hlast_eq]
        dsimp only []
        have hlc_inv : P.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hP)
        have htrim_s : polyOpsScale (zmodFieldOps p) ((zmodFieldOps p).inv P.leadingCoeff)
            (polyToList P) = polyToList (P * C P.leadingCoeff⁻¹) := by
          have h1 : trimList 0 (polyOpsScale (zmodFieldOps p) ((zmodFieldOps p).inv P.leadingCoeff)
              (polyToList P)) = polyOpsScale (zmodFieldOps p) ((zmodFieldOps p).inv P.leadingCoeff)
              (polyToList P) := by
            simp only [polyOpsScale, polyOpsTrim, zmodFieldOps, beq_false_of_ne hlc_inv,
              Bool.false_eq_true, ↓reduceIte]
            exact trimList_idem 0 _
          rw [eq_polyToList_of_trim _ h1]
          congr 1
          rw [listToPoly_scale, listToPoly_polyToList, mul_comm]
          rfl
        have htrim_c : polyOpsTrim (zmodFieldOps p) [(zmodFieldOps p).inv P.leadingCoeff] =
            polyToList (C P.leadingCoeff⁻¹) := by
          simp only [polyOpsTrim, zmodFieldOps]
          rw [← polyToList_C_ne_zero hlc_inv]
          exact trimList_polyToList (C P.leadingCoeff⁻¹)
        simp only [hP, ↓reduceIte, hQ_nil]
        exact Prod.ext htrim_s (Prod.ext htrim_c rfl)
    · rw [polyXGCD_ne_zero hQ]
      have hQ_ne : polyToList Q ≠ [] := fun h ↦ hQ ((polyToList_eq_nil_iff Q).mp h)
      have hQ_empty : (polyToList Q).isEmpty = false := List.isEmpty_eq_false_iff.mpr hQ_ne
      simp only [hQ_empty, Bool.false_eq_true, ↓reduceIte]
      rw [polyOpsDivMod_eq P Q hQ]
      dsimp only []
      have hr_len : (polyToList (P % Q)).length < (polyToList Q).length := by
        by_cases hr0 : P % Q = 0
        · rw [(polyToList_eq_nil_iff _).mpr hr0, List.length_nil]
          exact List.length_pos_of_ne_nil hQ_ne
        · have hlt : (P % Q).degree < Q.degree := degree_mod_lt P hQ
          have hlt_nat : (P % Q).natDegree < Q.natDegree := natDegree_lt_natDegree hr0 hlt
          simp only [polyToList, hr0, hQ, ↓reduceIte, List.length_map, List.length_range]
          omega
      rw [ih Q (P % Q) (by omega)]
      dsimp only []
      rw [polyOpsMul_eq, polyOpsSub_eq]

lemma polyOpsXGCD_eq {p : ℕ} [Fact p.Prime] (P Q : Polynomial (ZMod p)) :
    polyOpsXGCD (zmodFieldOps p) (polyToList P) (polyToList Q) =
      let res := polyXGCD P Q
      (polyToList res.1, polyToList res.2.1, polyToList res.2.2) :=
  polyOpsXGCDStep_eq ((polyToList Q).length + 1) P Q le_rfl

end

end Papers.arxiv_2611_22290
