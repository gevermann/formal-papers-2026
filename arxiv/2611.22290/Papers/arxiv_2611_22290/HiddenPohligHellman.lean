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

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Ring

/-!
# Pohlig–Hellman with a Hidden Target (`sec_reduction.tex`, Lemma 7)

Formalizes Lemma 7 (`lem:ph`, `sec_reduction.tex:34–52`) of Yuwen Zhou
(`arXiv:2611.22290v1`): given an explicit basis `(C_1, …, C_m)` of a finite
abelian `q`-group `H = ⨁_{i=1}^m ⟨C_i⟩` with `C_i` of order `q^{f_i}` and a
hidden target `R ∈ H`, the digit-by-digit Pohlig–Hellman routine recovers the
unique coefficients `κ_i ∈ [0, q^{f_i})` with `R = ∑_i κ_i • C_i` using at
most `f * q^m` comparisons (`f = max_i f_i`).
-/

namespace Papers.arxiv_2611_22290

public section

/-- An explicit direct-sum basis `(C_1, …, C_m)` of an abelian `q`-group `H`
where `C_i` has additive order `q ^ f i` (`sec_reduction.tex:35–36`). -/
structure AbelianQGroupBasis (H : Type*) [AddCommGroup H] (q m : ℕ) (f : Fin m → ℕ) where
  /-- `q` is prime (`q ≥ 2`). -/
  q_prime : q.Prime
  /-- Explicit basis elements `C_i`. -/
  basis : Fin m → H
  /-- Each `C_i` has order `q ^ f i`. -/
  order_basis : ∀ i : Fin m, addOrderOf (basis i) = q ^ f i
  /-- Every `R ∈ H` has a unique representation `∑ i, κ i • C_i` with `κ i < q ^ f i`. -/
  unique_repr : ∀ R : H, ∃! κ : Fin m → ℕ, (∀ i, κ i < q ^ f i) ∧ R = ∑ i, κ i • basis i

/-- Maximum exponent `f = max_i f_i` (`sec_reduction.tex:36`). -/
def maxExp {m : ℕ} (f : Fin m → ℕ) : ℕ :=
  Finset.univ.sup f

private lemma le_maxExp {m : ℕ} (f : Fin m → ℕ) (i : Fin m) : f i ≤ maxExp f :=
  Finset.le_sup (Finset.mem_univ i)

/-- Single digit-recovery step at level `j` of Lemma 7 (`sec_reduction.tex:45–51`):
searches `c : Fin m → Fin q` (with `c i = 0` when `f i ≤ j`) to match `Δ`,
returning `(c, comparisonCount)`. -/
@[expose] noncomputable def phFindDigits {H : Type*} [AddCommGroup H] [DecidableEq H]
    {q m : ℕ} {f : Fin m → ℕ} (B : AbelianQGroupBasis H q m f) (j : ℕ) (Δ : H) :
    (Fin m → ℕ) × ℕ :=
  let candidates : List (Fin m → Fin q) :=
    (Fintype.elems : Finset (Fin m → Fin q)).toList.filter
      (fun c ↦ ∀ i : Fin m, f i ≤ j → (c i : ℕ) = 0)
  let matchPred (c : Fin m → Fin q) : Bool :=
    decide (Δ = ∑ i : Fin m, (c i : ℕ) • ((q ^ (f i - 1)) • B.basis i))
  match candidates.find? (fun c ↦ matchPred c) with
  | some c => (fun i ↦ (c i : ℕ), candidates.length)
  | none => (fun _ ↦ 0, candidates.length)

private lemma phFindDigits_snd_le {H : Type*} [AddCommGroup H] [DecidableEq H]
    {q m : ℕ} {f : Fin m → ℕ} (B : AbelianQGroupBasis H q m f) (j : ℕ) (Δ : H) :
    (phFindDigits B j Δ).snd ≤ q ^ m := by
  unfold phFindDigits
  dsimp only []
  have hlen : ((Fintype.elems : Finset (Fin m → Fin q)).toList.filter
      (fun c ↦ ∀ i : Fin m, f i ≤ j → (c i : ℕ) = 0)).length ≤ q ^ m := by
    calc ((Fintype.elems : Finset (Fin m → Fin q)).toList.filter _).length
        ≤ (Fintype.elems : Finset (Fin m → Fin q)).toList.length :=
          List.length_filter_le _ _
      _ = Fintype.card (Fin m → Fin q) := Finset.length_toList _
      _ = q ^ m := by simp [Fintype.card_fin]
  split <;> exact hlen

/-- Recursive downward loop from `j = fMax` down to `target`: `phDown B R fMax steps`
processes levels `fMax - 1, fMax - 2, …, fMax - steps`. -/
@[expose] noncomputable def phDown {H : Type*} [AddCommGroup H] [DecidableEq H]
    {q m : ℕ} {f : Fin m → ℕ} (B : AbelianQGroupBasis H q m f) (R : H) (fMax : ℕ) :
    ℕ → (Fin m → ℕ) × ℕ
  | 0 => (fun _ ↦ 0, 0)
  | k + 1 =>
    let prev := phDown B R fMax k
    let j := fMax - (k + 1)
    let Rj := (q ^ j) • R
    let Δ := Rj - ∑ i : Fin m, prev.fst i • ((q ^ j) • B.basis i)
    let res := phFindDigits B j Δ
    let κ' := fun i : Fin m ↦
      if j < f i then prev.fst i + res.fst i * q ^ (f i - 1 - j) else 0
    (κ', prev.snd + res.snd)

/-- Digit-by-digit Pohlig–Hellman algorithm (`lem:ph`, `sec_reduction.tex:42–52`),
returning `(κ, comparisonCount)`. -/
@[expose] noncomputable def hiddenPohligHellman {H : Type*} [AddCommGroup H] [DecidableEq H]
    {q m : ℕ} {f : Fin m → ℕ} (B : AbelianQGroupBasis H q m f) (R : H) :
    (Fin m → ℕ) × ℕ :=
  phDown B R (maxExp f) (maxExp f)

private lemma nsmul_mod_of_nsmul_eq_zero {H : Type*} [AddCommGroup H] {M : ℕ} {x : H}
    (hx : M • x = 0) (a : ℕ) : a • x = (a % M) • x := by
  conv_lhs =>
    rw [← Nat.div_add_mod a M, add_nsmul, mul_nsmul', smul_comm, hx, smul_zero, zero_add]

private lemma nsmul_basis_eq_mod {H : Type*} [AddCommGroup H] {q m : ℕ} {f : Fin m → ℕ}
    (B : AbelianQGroupBasis H q m f) (i : Fin m) (a : ℕ) :
    a • B.basis i = (a % q ^ f i) • B.basis i :=
  nsmul_mod_of_nsmul_eq_zero (by rw [← B.order_basis i, addOrderOf_nsmul_eq_zero]) a

private lemma q_pow_nsmul_basis_eq_zero {H : Type*} [AddCommGroup H] {q m : ℕ} {f : Fin m → ℕ}
    (B : AbelianQGroupBasis H q m f) (i : Fin m) {j : ℕ} (hle : f i ≤ j) :
    (q ^ j) • B.basis i = 0 := by
  rw [show j = (j - f i) + f i by omega, pow_add, mul_nsmul', ← B.order_basis i,
    addOrderOf_nsmul_eq_zero, smul_zero]

private lemma basis_modEq_of_sum_eq {H : Type*} [AddCommGroup H] {q m : ℕ} {f : Fin m → ℕ}
    (B : AbelianQGroupBasis H q m f) (a b : Fin m → ℕ)
    (hsum : ∑ i : Fin m, a i • B.basis i = ∑ i : Fin m, b i • B.basis i) :
    ∀ i : Fin m, a i % q ^ f i = b i % q ^ f i := by
  have hq0 : 0 < q := B.q_prime.pos
  have ha_lt : ∀ i, a i % q ^ f i < q ^ f i := fun i ↦ Nat.mod_lt _ (pow_pos hq0 _)
  have hb_lt : ∀ i, b i % q ^ f i < q ^ f i := fun i ↦ Nat.mod_lt _ (pow_pos hq0 _)
  let R := ∑ i : Fin m, a i • B.basis i
  have hRa : R = ∑ i : Fin m, (a i % q ^ f i) • B.basis i := by
    dsimp only [R]
    refine Finset.sum_congr rfl fun i _ ↦ nsmul_basis_eq_mod B i (a i)
  have hRb : R = ∑ i : Fin m, (b i % q ^ f i) • B.basis i := by
    dsimp only [R]
    rw [hsum]
    refine Finset.sum_congr rfl fun i _ ↦ nsmul_basis_eq_mod B i (b i)
  obtain ⟨κ, _, huniq⟩ := B.unique_repr R
  have h1 := huniq (fun i ↦ a i % q ^ f i) ⟨ha_lt, hRa⟩
  have h2 := huniq (fun i ↦ b i % q ^ f i) ⟨hb_lt, hRb⟩
  intro i
  exact congrFun (h1.trans h2.symm) i

private lemma phFindDigits_exact {H : Type*} [AddCommGroup H] [DecidableEq H]
    {q m : ℕ} {f : Fin m → ℕ} (B : AbelianQGroupBasis H q m f) (j : ℕ)
    (c : Fin m → ℕ) (hc_lt : ∀ i, c i < q) (hc_zero : ∀ i, f i ≤ j → c i = 0)
    (Δ : H) (hΔ : Δ = ∑ i : Fin m, c i • ((q ^ (f i - 1)) • B.basis i)) :
    (phFindDigits B j Δ).fst = c := by
  have hq0 : 0 < q := B.q_prime.pos
  have : NeZero q := ⟨hq0.ne'⟩
  let cFin : Fin m → Fin q := fun i ↦ ⟨c i, hc_lt i⟩
  have hcFin_mem : cFin ∈ (Fintype.elems : Finset (Fin m → Fin q)).toList.filter
      (fun d ↦ ∀ i : Fin m, f i ≤ j → (d i : ℕ) = 0) := by
    rw [List.mem_filter, Finset.mem_toList]
    refine ⟨Fintype.complete cFin, by simpa [cFin] using hc_zero⟩
  have hmatch : decide (Δ = ∑ i : Fin m, (cFin i : ℕ) • ((q ^ (f i - 1)) • B.basis i)) =
      true := by
    simp [cFin, hΔ]
  unfold phFindDigits
  dsimp only []
  have hne : ((Fintype.elems : Finset (Fin m → Fin q)).toList.filter
      (fun d ↦ ∀ i : Fin m, f i ≤ j → (d i : ℕ) = 0)).find?
      (fun d ↦ decide (Δ = ∑ i : Fin m, (d i : ℕ) • ((q ^ (f i - 1)) • B.basis i))) ≠ none := by
    intro hnone
    rw [List.find?_eq_none] at hnone
    exact absurd hmatch (Bool.eq_false_iff.mpr (hnone cFin hcFin_mem) ▸ by decide)
  cases hfind : ((Fintype.elems : Finset (Fin m → Fin q)).toList.filter
      (fun d ↦ ∀ i : Fin m, f i ≤ j → (d i : ℕ) = 0)).find?
      (fun d ↦ decide (Δ = ∑ i : Fin m, (d i : ℕ) • ((q ^ (f i - 1)) • B.basis i))) with
  | none => exact absurd hfind hne
  | some d =>
    have hd_spec := List.find?_some hfind
    have hd_mem := List.mem_of_find?_eq_some hfind
    rw [List.mem_filter] at hd_mem
    have hd_zero : ∀ i, f i ≤ j → (d i : ℕ) = 0 := by simpa using hd_mem.right
    have hΔd : Δ = ∑ i : Fin m, (d i : ℕ) • ((q ^ (f i - 1)) • B.basis i) :=
      of_decide_eq_true hd_spec
    have hsum_eq : ∑ i : Fin m, (d i * q ^ (f i - 1)) • B.basis i =
        ∑ i : Fin m, (c i * q ^ (f i - 1)) • B.basis i := by
      calc ∑ i : Fin m, (d i * q ^ (f i - 1)) • B.basis i
          = ∑ i : Fin m, (d i : ℕ) • ((q ^ (f i - 1)) • B.basis i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [mul_nsmul']
        _ = Δ := hΔd.symm
        _ = ∑ i : Fin m, c i • ((q ^ (f i - 1)) • B.basis i) := hΔ
        _ = ∑ i : Fin m, (c i * q ^ (f i - 1)) • B.basis i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [mul_nsmul']
    have hmod := basis_modEq_of_sum_eq B _ _ hsum_eq
    ext i
    by_cases hfi : f i ≤ j
    · simp [hc_zero i hfi, hd_zero i hfi]
    · have hfi_pos : 1 ≤ f i := by omega
      have hpow_eq : q ^ f i = q * q ^ (f i - 1) := by
        conv_lhs => rw [show f i = (f i - 1) + 1 by omega, pow_succ']
      have hdi_lt : (d i : ℕ) * q ^ (f i - 1) < q ^ f i := by
        rw [hpow_eq]; exact Nat.mul_lt_mul_of_pos_right (d i).isLt (pow_pos hq0 _)
      have hci_lt : c i * q ^ (f i - 1) < q ^ f i := by
        rw [hpow_eq]; exact Nat.mul_lt_mul_of_pos_right (hc_lt i) (pow_pos hq0 _)
      have heq := hmod i
      rw [Nat.mod_eq_of_lt hdi_lt, Nat.mod_eq_of_lt hci_lt] at heq
      exact Nat.eq_of_mul_eq_mul_right (pow_pos hq0 _) heq

private lemma phDown_spec {H : Type*} [AddCommGroup H] [DecidableEq H]
    {q m : ℕ} {f : Fin m → ℕ} (B : AbelianQGroupBasis H q m f) (R : H) :
    ∀ k ≤ maxExp f,
      (∀ i : Fin m, (phDown B R (maxExp f) k).fst i < q ^ (f i - (maxExp f - k))) ∧
      (q ^ (maxExp f - k)) • R =
        ∑ i : Fin m, (phDown B R (maxExp f) k).fst i • ((q ^ (maxExp f - k)) • B.basis i) ∧
      (phDown B R (maxExp f) k).snd ≤ k * q ^ m := by
  have hq0 : 0 < q := B.q_prime.pos
  obtain ⟨x, ⟨hx_lt, hRx⟩, _⟩ := B.unique_repr R
  intro k hk_le
  induction k with
  | zero =>
    simp only [phDown, Nat.sub_zero]
    refine ⟨fun i ↦ pow_pos hq0 _, ?_, Nat.zero_le _⟩
    have hzero : ∀ i : Fin m, (q ^ maxExp f) • B.basis i = 0 :=
      fun i ↦ q_pow_nsmul_basis_eq_zero B i (le_maxExp f i)
    calc (q ^ maxExp f) • R
        = (q ^ maxExp f) • ∑ i : Fin m, x i • B.basis i := by rw [hRx]
      _ = ∑ i : Fin m, x i • ((q ^ maxExp f) • B.basis i) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_comm]
      _ = 0 := Finset.sum_eq_zero fun i _ ↦ by rw [hzero i, smul_zero]
      _ = ∑ i : Fin m, (0 : ℕ) • ((q ^ maxExp f) • B.basis i) := by simp
  | succ k ih =>
    obtain ⟨ih_lt, ih_eq, ih_cnt⟩ := ih (by omega)
    set j := maxExp f - (k + 1)
    set prev := phDown B R (maxExp f) k
    have hj_succ : j + 1 = maxExp f - k := by omega
    have hRj_sum : (q ^ j) • R = ∑ i : Fin m, x i • ((q ^ j) • B.basis i) := by
      rw [hRx, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_comm]
    -- Compare `(q ^ (j + 1)) • R` with `q • ∑ i, prev.fst i • ((q ^ j) • B.basis i)`
    have hmod_next : ∀ i : Fin m,
        x i % q ^ (f i - (j + 1)) = prev.fst i := by
      have hsum_next : ∑ i : Fin m, (x i * q ^ (j + 1)) • B.basis i =
          ∑ i : Fin m, (prev.fst i * q ^ (j + 1)) • B.basis i := by
        calc ∑ i : Fin m, (x i * q ^ (j + 1)) • B.basis i
            = (q ^ (j + 1)) • R := by
              rw [hRx, Finset.smul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [mul_nsmul', smul_comm]
          _ = (q ^ (maxExp f - k)) • R := by rw [hj_succ]
          _ = ∑ i : Fin m, prev.fst i • ((q ^ (maxExp f - k)) • B.basis i) := ih_eq
          _ = ∑ i : Fin m, (prev.fst i * q ^ (j + 1)) • B.basis i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← hj_succ, mul_nsmul']
      have hmod := basis_modEq_of_sum_eq B _ _ hsum_next
      intro i
      by_cases hfi : f i ≤ j + 1
      · have h0 : f i - (j + 1) = 0 := by omega
        have hlt := ih_lt i
        rw [← hj_succ, h0, pow_zero] at hlt
        rw [h0, pow_zero, Nat.mod_one]
        omega
      · have hsplit : f i = (f i - (j + 1)) + (j + 1) := by omega
        have hmul_mod := hmod i
        rw [hsplit, pow_add q (f i - (j + 1)) (j + 1), Nat.mul_mod_mul_right,
          Nat.mul_mod_mul_right] at hmul_mod
        have hdiv_eq := Nat.eq_of_mul_eq_mul_right (pow_pos hq0 (j + 1)) hmul_mod
        have hprev_lt : prev.fst i < q ^ (f i - (j + 1)) := by
          rw [← hj_succ] at ih_lt; exact ih_lt i
        rwa [Nat.mod_eq_of_lt hprev_lt] at hdiv_eq
    -- Define the true digits `c i` at level `j`
    let c : Fin m → ℕ := fun i ↦
      if j < f i then (x i % q ^ (f i - j)) / q ^ (f i - 1 - j) else 0
    have hc_lt : ∀ i, c i < q := by
      intro i
      dsimp only [c]
      split_ifs with hfi
      · rw [Nat.div_lt_iff_lt_mul (pow_pos hq0 _), ← pow_succ',
          show f i - 1 - j + 1 = f i - j by omega]
        exact Nat.mod_lt _ (pow_pos hq0 _)
      · exact hq0
    have hc_zero : ∀ i, f i ≤ j → c i = 0 := by
      intro i hfi
      simp [c, show ¬(j < f i) by omega]
    have hx_split : ∀ i : Fin m, j < f i →
        x i % q ^ (f i - j) = prev.fst i + c i * q ^ (f i - 1 - j) := by
      intro i hfi
      have hsub_eq : f i - j = (f i - 1 - j) + 1 := by omega
      have hpow_split : q ^ (f i - j) = q * q ^ (f i - 1 - j) := by
        rw [hsub_eq, pow_succ']
      have hmod_mod : (x i % q ^ (f i - j)) % q ^ (f i - 1 - j) = prev.fst i := by
        have hdvd : q ^ (f i - 1 - j) ∣ q ^ (f i - j) :=
          Nat.pow_dvd_pow q (by omega)
        rw [Nat.mod_mod_of_dvd _ hdvd, show f i - 1 - j = f i - (j + 1) by omega, hmod_next i]
      have hdiv_add := Nat.div_add_mod (x i % q ^ (f i - j)) (q ^ (f i - 1 - j))
      have hc_eq : c i = (x i % q ^ (f i - j)) / q ^ (f i - 1 - j) := by simp [c, hfi]
      rw [← hc_eq, hmod_mod, mul_comm, add_comm] at hdiv_add
      exact hdiv_add.symm
    have hΔ_eq : (q ^ j) • R - ∑ i : Fin m, prev.fst i • ((q ^ j) • B.basis i) =
        ∑ i : Fin m, c i • ((q ^ (f i - 1)) • B.basis i) := by
      rw [hRj_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hfi : j < f i
      · have hord_j : (q ^ (f i - j)) • ((q ^ j) • B.basis i) = 0 := by
          rw [← mul_nsmul', ← pow_add, show f i - j + j = f i by omega, ← B.order_basis i,
            addOrderOf_nsmul_eq_zero]
        have hx_mod_smul := nsmul_mod_of_nsmul_eq_zero hord_j (x i)
        rw [hx_mod_smul, hx_split i hfi, add_nsmul, add_sub_cancel_left, ← mul_nsmul',
          ← mul_nsmul', mul_assoc, ← pow_add, show f i - 1 - j + j = f i - 1 by omega]
      · have hzero_j := q_pow_nsmul_basis_eq_zero B i (show f i ≤ j by omega)
        simp [c, hfi, hzero_j]
    have hfind_eq := phFindDigits_exact B j c hc_lt hc_zero _ hΔ_eq
    have hfind_cnt := phFindDigits_snd_le B j
      ((q ^ j) • R - ∑ i : Fin m, prev.fst i • ((q ^ j) • B.basis i))
    dsimp only [phDown]
    rw [hfind_eq]
    refine ⟨fun i ↦ ?_, ?_, ?_⟩
    · split_ifs with hfi
      · change prev.fst i + c i * q ^ (f i - 1 - j) < q ^ (f i - j)
        rw [← hx_split i hfi]
        exact Nat.mod_lt _ (pow_pos hq0 _)
      · exact pow_pos hq0 _
    · change (q ^ j) • R = ∑ i : Fin m,
        (if j < f i then prev.fst i + c i * q ^ (f i - 1 - j) else 0) •
          ((q ^ j) • B.basis i)
      rw [hRj_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hfi
      · have hord_j : (q ^ (f i - j)) • ((q ^ j) • B.basis i) = 0 := by
          rw [← mul_nsmul', ← pow_add, show f i - j + j = f i by omega, ← B.order_basis i,
            addOrderOf_nsmul_eq_zero]
        rw [nsmul_mod_of_nsmul_eq_zero hord_j (x i), hx_split i hfi]
      · have hzero_j := q_pow_nsmul_basis_eq_zero B i (show f i ≤ j by omega)
        simp [hzero_j]
    · calc prev.snd + (phFindDigits B j _).snd
          ≤ k * q ^ m + q ^ m := Nat.add_le_add ih_cnt hfind_cnt
        _ = (k + 1) * q ^ m := by ring

/-- **Lemma 7 (`lem:ph`, `sec_reduction.tex:34–40`)**:
For any abelian `q`-group `H = ⨁_{i=1}^m ⟨C_i⟩` with `C_i` of order `q^{f_i}` and
any `R ∈ H`, `hiddenPohligHellman B R` recovers `κ_i < q^{f_i}` such that
`R = ∑_i κ_i • C_i`, making at most `maxExp f * q^m` comparisons. -/
theorem lem_ph {H : Type*} [AddCommGroup H] [DecidableEq H]
    {q m : ℕ} {f : Fin m → ℕ} (B : AbelianQGroupBasis H q m f) (R : H) :
    let res := hiddenPohligHellman B R
    (∀ i : Fin m, res.fst i < q ^ f i) ∧
    R = ∑ i : Fin m, res.fst i • B.basis i ∧
    res.snd ≤ maxExp f * q ^ m := by
  have hspec := phDown_spec B R (maxExp f) le_rfl
  simpa [hiddenPohligHellman] using hspec

end

end Papers.arxiv_2611_22290
