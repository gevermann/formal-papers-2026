module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter M. Higgins, "Combinatorial results
   for semigroups of order-preserving mappings", arXiv:2611.15369 (v1),
   https://arxiv.org/abs/2611.15369. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# The orbit-number distribution on `𝒪_n` (Theorem 3.12)

Section 3 of Higgins, *Combinatorial results for semigroups of order-preserving mappings*
(`main.tex:898–990`).

Theorem 3.12 gives the distribution `p(n, k)` of the number of orbits of a random member of
`𝒪_n` by the explicit formula (3.13),
`p(n, k) = 2k (n-1)(n-2)⋯(n-k+1) / ((n+1)(n+2)⋯(n+k))`, and then locates its mode. Here
`pO n k` is the right-hand side of (3.13). We prove the recurrence (3.18) and the monotonicity
criterion (3.19) for this formula, and show that the stated mode is off by one: the mode is the
*least* `k` with `n ≤ 2k(k+1)`, i.e. `⌈(√(1+2n) - 1)/2⌉` (which equals `⌊(√(1+2n) + 1)/2⌋`
when `1 + 2n` is not a perfect square, and gives the smaller of the two modes when `1 + 2n` is
a perfect square), not `⌊(√(1+2n) - 1)/2⌋`.

## Main declarations

- `pO`: the formula (3.13).
- `pO_succ` (3.18) and `pO_lt_pO_succ_iff`, `pO_succ_le_pO_iff` (3.19).
- `theorem_3_12_mode`: the corrected mode statement.
- `theorem_3_12_mode_counterexample`: for `n = 5`, `⌊(√11 - 1)/2⌋ = 1`, `11` is not a square,
  and yet `p(5, 2) > p(5, 1)`.
-/

public section

open Finset

namespace Papers.arxiv_2611_15369

/-- The formula (3.13): `p(n, k) = 2k ∏_{j=1}^{k-1} (n - j) / ∏_{j=1}^{k} (n + j)`. -/
noncomputable def pO (n k : ℕ) : ℚ :=
  2 * k * (∏ j ∈ range (k - 1), ((n : ℚ) - 1 - j)) / ∏ j ∈ range k, ((n : ℚ) + 1 + j)

theorem pO_def (n k : ℕ) :
    pO n k = 2 * k * (∏ j ∈ range (k - 1), ((n : ℚ) - 1 - j)) /
      ∏ j ∈ range k, ((n : ℚ) + 1 + j) := by
  rw [pO]

/-- **(3.18).** `p(n, k+1) = p(n, k) · (k+1)/k · (n-k)/(n+k+1)` for `k ≥ 1`. -/
theorem pO_succ (n k : ℕ) (hk : 1 ≤ k) :
    pO n (k + 1) = pO n k * ((k + 1) / k) * ((n - k) / (n + k + 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hden : ∀ m : ℕ, (0 : ℚ) < ∏ j ∈ range m, ((n : ℚ) + 1 + j) :=
    fun m ↦ prod_pos fun j _ ↦ by positivity
  rw [pO_def, pO_def, show k + 1 + 1 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega,
    prod_range_succ, prod_range_succ (fun j : ℕ ↦ (n : ℚ) + 1 + j) (k + 1)]
  have h1 := hden (k + 1)
  field_simp
  push_cast
  ring

theorem prod_sub_pos {n k : ℕ} (hk : k ≤ n) : (0 : ℚ) < ∏ j ∈ range (k - 1), ((n : ℚ) - 1 - j) :=
  prod_pos fun j hj ↦ by
    have : j + 2 ≤ n := by simp only [mem_range] at hj; omega
    have : (j : ℚ) + 2 ≤ n := by exact_mod_cast this
    linarith

theorem pO_pos {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) : 0 < pO n k := by
  rw [pO_def]
  have := prod_sub_pos hk
  have : (0 : ℚ) < ∏ j ∈ range k, ((n : ℚ) + 1 + j) := prod_pos fun j _ ↦ by positivity
  have : (0 : ℚ) < k := by exact_mod_cast hk1
  positivity

theorem pO_succ_sub (n k : ℕ) (hk : 1 ≤ k) :
    pO n (k + 1) - pO n k = pO n k * ((n - 2 * k * (k + 1)) / (k * (n + k + 1))) := by
  rw [pO_succ n k hk]
  have : (0 : ℚ) < k := by exact_mod_cast hk
  field_simp
  ring

/-- **(3.19).** For `1 ≤ k < n`, `p(n, k) < p(n, k+1)` iff `2k(k+1) < n`. -/
theorem pO_lt_pO_succ_iff {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    pO n k < pO n (k + 1) ↔ 2 * k * (k + 1) < n := by
  have hp := pO_pos hk hkn.le
  have hd : (0 : ℚ) < k * (n + k + 1) := by
    have : (0 : ℚ) < k := by exact_mod_cast hk
    positivity
  rw [← sub_pos, pO_succ_sub n k hk, mul_pos_iff_of_pos_left hp, div_pos_iff_of_pos_right hd,
    sub_pos]
  exact_mod_cast Iff.rfl

/-- **(3.19), converse.** For `1 ≤ k < n`, `p(n, k+1) ≤ p(n, k)` iff `n ≤ 2k(k+1)`. -/
theorem pO_succ_le_pO_iff {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    pO n (k + 1) ≤ pO n k ↔ n ≤ 2 * k * (k + 1) := by
  rw [← not_lt, pO_lt_pO_succ_iff hk hkn, not_lt]

theorem le_of_chain {f : ℕ → ℚ} {a b : ℕ} (hab : a ≤ b)
    (h : ∀ j, a ≤ j → j < b → f j ≤ f (j + 1)) : f a ≤ f b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih => exact (ih fun j h1 h2 ↦ h j h1 (by omega)).trans (h b hab (by omega))

theorem le_of_chain_down {f : ℕ → ℚ} {a b : ℕ} (hab : a ≤ b)
    (h : ∀ j, a ≤ j → j < b → f (j + 1) ≤ f j) : f b ≤ f a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih => exact (h b hab (by omega)).trans (ih fun j h1 h2 ↦ h j h1 (by omega))

theorem exists_le_two_mul (n : ℕ) : ∃ k, n ≤ 2 * k * (k + 1) := ⟨n, by nlinarith⟩

/-- **Theorem 3.12 (mode), corrected.** For `n ≥ 1`, the formula (3.13) attains its maximum
over `1 ≤ k ≤ n` at the least `m` with `n ≤ 2m(m+1)`; it increases strictly before `m`. -/
theorem theorem_3_12_mode (n : ℕ) (hn : 1 ≤ n) :
    let m := Nat.find (exists_le_two_mul n)
    1 ≤ m ∧ m ≤ n ∧ (∀ k, 1 ≤ k → k < m → pO n k < pO n (k + 1)) ∧
      ∀ k, 1 ≤ k → k ≤ n → pO n k ≤ pO n m := by
  intro m
  have hm : n ≤ 2 * m * (m + 1) := Nat.find_spec (exists_le_two_mul n)
  have hmin : ∀ k < m, 2 * k * (k + 1) < n := fun k hk ↦
    not_le.mp (Nat.find_min (exists_le_two_mul n) hk)
  have hm1 : 1 ≤ m := by
    by_contra h
    have : m = 0 := by omega
    rw [this] at hm
    omega
  have hmn : m ≤ n := Nat.find_min' _ (by nlinarith)
  have hinc : ∀ k, 1 ≤ k → k < m → pO n k < pO n (k + 1) := fun k hk hkm ↦ by
    have := hmin k hkm
    exact (pO_lt_pO_succ_iff hk (by nlinarith)).mpr this
  refine ⟨hm1, hmn, hinc, fun k hk hkn ↦ ?_⟩
  rcases le_total k m with hkm | hkm
  · exact le_of_chain hkm fun j hj hjm ↦ (hinc j (by omega) hjm).le
  · refine le_of_chain_down hkm fun j hj hjk ↦ (pO_succ_le_pO_iff (by omega) (by omega)).mpr ?_
    calc n ≤ 2 * m * (m + 1) := hm
      _ ≤ 2 * j * (j + 1) := by gcongr

/-- **Theorem 3.12 (mode): counterexample to the stated value.** For `n = 5`, `1 + 2n = 11` is
not a perfect square and `⌊(√(1+2n) - 1)/2⌋ = 1`, so Theorem 3.12 asserts a unique mode at
`k = 1`; but `p(5, 2) > p(5, 1)`. -/
theorem theorem_3_12_mode_counterexample :
    ⌊(Real.sqrt (1 + 2 * 5) - 1) / 2⌋ = 1 ∧ ¬IsSquare (1 + 2 * 5 : ℕ) ∧ pO 5 1 < pO 5 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Int.floor_eq_iff, show (1 + 2 * 5 : ℝ) = 11 by norm_num]
    have h3 : (3 : ℝ) ≤ Real.sqrt 11 := Real.le_sqrt_of_sq_le (by norm_num)
    have h4 : Real.sqrt 11 < 5 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    constructor
    · norm_num; linarith
    · norm_num; linarith
  · rintro ⟨r, hr⟩
    have : r ≤ 3 ∨ 4 ≤ r := by omega
    rcases this with h | h
    · have : r * r ≤ 9 := by nlinarith
      omega
    · have : 16 ≤ r * r := by nlinarith
      omega
  · simp only [pO_def]
    norm_num [prod_range_succ]

end Papers.arxiv_2611_15369
