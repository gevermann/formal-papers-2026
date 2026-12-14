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

public import Papers.arxiv_2611_15369.Section2Orbits
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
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

/-- Number `NO(n, k)` of order-preserving maps on `Fin n` with `k` orbits. -/
noncomputable def NO (n k : ℕ) : ℕ := #{f ∈ orderPres n | numOrbits f = k}

/-- Empirical probability `p(n, k)` that a random map in `𝒪_n` has `k` orbits. -/
noncomputable def probOrderPresOrbits (n k : ℕ) : ℚ :=
  (NO n k : ℚ) / #(orderPres n)

/-- **Lemma 3.15** (additive form). For `n ≥ 1` and `1 ≤ k ≤ n`,
`NO(n, k + 1) + 2 * NO(n, k) + NO(n, k - 1) = NO(n + 1, k)`. -/
theorem lemma_3_15_add (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    NO n (k + 1) + 2 * NO n k + NO n (k - 1) = NO (n + 1) k := by
  have h0 : NO n 0 = 0 := by
    simp only [NO, Finset.card_eq_zero, Finset.filter_eq_empty_iff, mem_orderPres]
    intro f hf
    rw [numOrbits_eq_card_fixedPoints hf, Fintype.card_subtype]
    have hn_pos : 0 < n := by omega
    obtain ⟨x, hx, _⟩ := existsUnique_fixedPt_orbitRel hf ⟨0, hn_pos⟩
    have hpos : 0 < ({i : Fin n | f i = i} : Finset (Fin n)).card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1⟩⟩
    omega
  have htop : NO n (n + 1) = 0 := by
    simp only [NO, Finset.card_eq_zero, Finset.filter_eq_empty_iff, mem_orderPres]
    intro f hf
    rw [numOrbits_eq_card_fixedPoints hf, Fintype.card_subtype]
    have hle : ({i : Fin n | f i = i} : Finset (Fin n)).card ≤ n := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ f i = i)
    omega
  have hNO_le : ∀ m j : ℕ, 1 ≤ j → j ≤ m →
      NO m j = catalanConv (2 * j) (m - j) := fun m j hj hjm ↦
    card_orderPres_numOrbits m j hj hjm
  have hS : ∀ m j : ℕ, 1 ≤ j → j ≤ m →
      (NO m j : ℤ) = ((2 * m - 1).choose (m - j) : ℤ) -
        (if j < m then ((2 * m - 1).choose (m - j - 1) : ℤ) else 0) := by
    intro m j hj hjm
    rw [hNO_le m j hj hjm, catalanConv_two_mul_eq_diff m j hj hjm]
    split_ifs with hlt
    · have hle_c : (2 * m - 1).choose (m - j - 1) ≤ (2 * m - 1).choose (m - j) := by
        have hm1 : m - j - 1 + 1 = m - j := by omega
        rw [← hm1]
        exact choose_le_choose_succ (2 * m - 1) (m - j - 1) (by omega)
      omega
    · omega
  have hZ : (NO n (k + 1) : ℤ) + 2 * (NO n k : ℤ) + (NO n (k - 1) : ℤ) =
      (NO (n + 1) k : ℤ) := by
    have hrhs := hS (n + 1) k hk (by omega)
    have hlt_np1 : k < n + 1 := by omega
    simp only [hlt_np1, ↓reduceIte, show 2 * (n + 1) - 1 = (2 * n - 1) + 2 by omega,
      show n + 1 - k = (n - k) + 1 by omega, Nat.add_sub_cancel] at hrhs
    have hmid := hS n k hk hkn
    have hpascal2 : ∀ a b : ℕ,
        (((a + 2).choose (b + 1)) : ℤ) =
          ((a.choose (b + 1) : ℤ)) + 2 * (a.choose b : ℤ) +
            (if 1 ≤ b then (a.choose (b - 1) : ℤ) else 0) := by
      intro a b
      rcases b with _ | b
      · rw [Nat.choose_succ_succ (a + 1) 0, Nat.choose_succ_succ a 0, Nat.choose_zero_right]
        have hnot : ¬ (1 : ℕ) ≤ 0 := by omega
        simp only [hnot, ↓reduceIte, Nat.succ_eq_add_one, Nat.choose_zero_right, Nat.cast_one]
        push_cast
        ring
      · rw [Nat.choose_succ_succ (a + 1) (b + 1), Nat.choose_succ_succ a (b + 1),
          Nat.choose_succ_succ a b]
        have hle1 : 1 ≤ b + 1 := by omega
        simp only [hle1, ↓reduceIte, Nat.add_sub_cancel, Nat.succ_eq_add_one]
        push_cast
        ring
    have hA := hpascal2 (2 * n - 1) (n - k)
    have hB : (((2 * n - 1 + 2).choose (n - k) : ℤ)) =
        (if 1 ≤ n - k then ((2 * n - 1).choose (n - k) : ℤ) else 1) +
        (if 1 ≤ n - k then 2 * ((2 * n - 1).choose (n - k - 1) : ℤ) else 0) +
        (if 2 ≤ n - k then ((2 * n - 1).choose (n - k - 2) : ℤ) else 0) := by
      rcases hnk : n - k with _ | _ | m
      · simp
      · simp [Nat.choose_succ_succ, Nat.choose_zero_right]
        omega
      · have hp1 := hpascal2 (2 * n - 1) (m + 1)
        simpa [show m + 1 + 1 = m + 2 by omega] using hp1
    by_cases hk1 : k = 1 <;> by_cases hkn_eq : k = n
    · subst hk1; subst hkn_eq
      simp only [h0, htop, Nat.cast_zero, add_zero, zero_add]
      rw [hNO_le 1 1 le_rfl le_rfl, hNO_le 2 1 le_rfl (by omega),
        catalanConv_two_mul_eq_diff 1 1 le_rfl le_rfl,
        catalanConv_two_mul_eq_diff 2 1 le_rfl (by omega)]
      norm_num [Nat.choose]
    · subst hk1
      have hkp1 : 1 + 1 ≤ n := by omega
      have hup := hS n 2 (by omega) hkp1
      simp only [h0, Nat.cast_zero, add_zero]
      have h1_lt : 1 < n := by omega
      simp only [h1_lt, ↓reduceIte] at hmid
      have hnk1 : 1 ≤ n - 1 := by omega
      simp only [hnk1, ↓reduceIte] at hA hB
      by_cases h2n : 2 < n
      · simp only [h2n, ↓reduceIte] at hup
        have hnk2 : 2 ≤ n - 1 := by omega
        simp only [hnk2, ↓reduceIte] at hB
        have hc1 : n - 1 + 1 = n := by omega
        have hc2 : (2 * n - 1).choose n = (2 * n - 1).choose (n - 1) := by
          rw [show 2 * n - 1 = n + (n - 1) by omega, Nat.choose_symm_add]
        have hc3 : n - 1 - 1 = n - 2 := by omega
        have hc4 : n - 1 - 2 = n - 2 - 1 := by omega
        rw [hc1] at hrhs
        rw [hc1, hc2] at hA
        rw [hc3] at hmid hA hB
        rw [hc4] at hB
        linarith
      · have hn2 : n = 2 := by omega
        subst hn2
        norm_num [Nat.choose] at hup hrhs hmid
        linarith
    · subst hkn_eq
      have hkm1 : 1 ≤ k - 1 := by omega
      have hdn := hS k (k - 1) hkm1 (by omega)
      simp only [show k - (k - 1) = 1 by omega, show k - 1 < k by omega, ↓reduceIte,
        Nat.sub_self] at hdn
      simp only [htop, Nat.cast_zero, zero_add, lt_irrefl, ↓reduceIte,
        Nat.sub_self, Nat.choose_zero_right, Nat.cast_one] at *
      have hnot1 : ¬ (1 : ℕ) ≤ 0 := by omega
      have hnot2 : ¬ (2 : ℕ) ≤ 0 := by omega
      simp only [hnot1, hnot2, ↓reduceIte] at hA hB
      linarith
    · have hkm1 : 1 ≤ k - 1 := by omega
      have hkp1 : k + 1 ≤ n := by omega
      have hup := hS n (k + 1) (by omega) hkp1
      have hdn := hS n (k - 1) hkm1 (by omega)
      have hkn_lt : k < n := by omega
      have hkm1_lt : k - 1 < n := by omega
      simp only [hkn_lt, hkm1_lt, ↓reduceIte] at hmid hdn
      have hnk1 : 1 ≤ n - k := by omega
      simp only [hnk1, ↓reduceIte] at hA hB
      have h2' : n - k + 1 - 1 = n - k := by omega
      have h3 : n - (k + 1) = n - k - 1 := by omega
      have h4' : n - k - 1 - 1 = n - k - 2 := by omega
      rw [show n - (k - 1) = n - k + 1 by omega, h2'] at hdn
      rw [h3] at hup
      rw [h4'] at hup
      by_cases hk1n : k + 1 < n
      · simp only [hk1n, ↓reduceIte] at hup
        have hnk2 : 2 ≤ n - k := by omega
        simp only [hnk2, ↓reduceIte] at hB
        linarith
      · have hnot2 : ¬ 2 ≤ n - k := by omega
        simp only [hk1n, hnot2, ↓reduceIte] at hup hB
        linarith
  exact_mod_cast hZ

/-- **Lemma 3.15.** For `n ≥ 1` and `1 ≤ k ≤ n`,
`NO(n, k + 1) = NO(n + 1, k) - 2 * NO(n, k) - NO(n, k - 1)`. -/
theorem lemma_3_15 (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    NO n (k + 1) = NO (n + 1) k - 2 * NO n k - NO n (k - 1) := by
  have h := lemma_3_15_add n k hk hkn
  omega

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

/-- **(3.13).** For `1 ≤ k ≤ n`, the empirical orbit-count probability on `𝒪_n` equals `pO n k`. -/
theorem probOrderPresOrbits_eq_pO (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    probOrderPresOrbits n k = pO n k := by
  have hn : 1 ≤ n := by omega
  have hprob_eq : ∀ j : ℕ, 1 ≤ j → j ≤ n →
      probOrderPresOrbits n j =
        2 * (j : ℚ) * ((2 * n).choose (n - j) : ℚ) /
          (2 * (n : ℚ) * ((2 * n - 1).choose (n - 1) : ℚ)) := by
    intro j hj hjn
    rw [probOrderPresOrbits, NO, card_orderPres_numOrbits n j hj hjn, result_1_2 n hn]
    have hmul := mul_catalanConv (2 * j) (n - j) (by omega)
    have h2n : 2 * (n - j) + 2 * j = 2 * n := by omega
    rw [h2n] at hmul
    have hmulQ : (2 * (n : ℚ)) * (catalanConv (2 * j) (n - j) : ℚ) =
        2 * (j : ℚ) * ((2 * n).choose (n - j) : ℚ) := by
      exact_mod_cast hmul
    have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
    have hch_pos : (0 : ℚ) < (2 * n - 1).choose (n - 1) := by
      exact_mod_cast Nat.choose_pos (by omega : n - 1 ≤ 2 * n - 1)
    field_simp
    linarith
  induction k with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ (Nat.lt_succ_of_le hk)) with h1 | hm
    · have : m = 0 := by omega
      subst this
      rw [hprob_eq 1 le_rfl hkn, pO_def]
      simp only [zero_add, Nat.cast_one, Nat.sub_self, range_zero, prod_empty, mul_one]
      have hprod1 : (∏ j ∈ range 1, ((n : ℚ) + 1 + j)) = (n : ℚ) + 1 := by simp
      rw [hprod1]
      have hch2 : (2 * n).choose n = 2 * (2 * n - 1).choose (n - 1) := by
        have h1 := succ_mul_choose_eq' (2 * n - 1) (n - 1)
        have h2 : 2 * n - 1 + 1 = 2 * n := by omega
        have h3 : n - 1 + 1 = n := by omega
        rw [h2, h3] at h1
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) (by linarith)
      have hch1 : n * (2 * n).choose n = (n + 1) * (2 * n).choose (n - 1) := by
        have h1 := succ_mul_choose_eq' (2 * n - 1) n
        have h2 : 2 * n - 1 + 1 = 2 * n := by omega
        have hsym0 : (2 * n - 1).choose n = (2 * n - 1).choose (n - 1) := by
          rw [show 2 * n - 1 = n + (n - 1) by omega, Nat.choose_symm_add]
        have hsym1 : (2 * n).choose (n + 1) = (2 * n).choose (n - 1) := by
          rw [show 2 * n = (n + 1) + (n - 1) by omega, Nat.choose_symm_add]
        rw [h2, hsym0, hsym1] at h1
        nlinarith [h1, hch2]
      have hch1Q : (n : ℚ) * ((2 * n).choose n : ℚ) =
          ((n : ℚ) + 1) * ((2 * n).choose (n - 1) : ℚ) := by exact_mod_cast hch1
      have hch2Q : ((2 * n).choose n : ℚ) =
          2 * ((2 * n - 1).choose (n - 1) : ℚ) := by exact_mod_cast hch2
      have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
      have hch_pos : (0 : ℚ) < (2 * n - 1).choose (n - 1) := by
        exact_mod_cast Nat.choose_pos (by omega : n - 1 ≤ 2 * n - 1)
      field_simp
      nlinarith
    · have hm1 : 1 ≤ m := by omega
      have ihm := ih hm1 (by omega)
      rw [hprob_eq (m + 1) hk hkn, pO_succ n m hm1, ← ihm, hprob_eq m hm1 (by omega)]
      have hchoose : (n - m) * (2 * n).choose (n - m) =
          (n + m + 1) * (2 * n).choose (n - (m + 1)) := by
        have h1 := succ_mul_choose_eq' (2 * n - 1) (n - (m + 1))
        have h2 := succ_mul_choose_eq' (2 * n - 1) (n + m)
        have h2n : 2 * n - 1 + 1 = 2 * n := by omega
        have hnm : n - (m + 1) + 1 = n - m := by omega
        have hsym1 : (2 * n - 1).choose (n + m) = (2 * n - 1).choose (n - (m + 1)) := by
          rw [show 2 * n - 1 = (n + m) + (n - (m + 1)) by omega, Nat.choose_symm_add]
        have hsym2 : (2 * n).choose (n + m + 1) = (2 * n).choose (n - (m + 1)) := by
          rw [show 2 * n = (n + m + 1) + (n - (m + 1)) by omega, Nat.choose_symm_add]
        rw [h2n, hnm] at h1
        rw [h2n, hsym1, hsym2] at h2
        linarith
      have hmn_le : m ≤ n := by omega
      have hchooseQ : ((n - m : ℕ) : ℚ) * ((2 * n).choose (n - m) : ℚ) =
          ((n : ℚ) + m + 1) * ((2 * n).choose (n - (m + 1)) : ℚ) := by
        exact_mod_cast hchoose
      rw [Nat.cast_sub hmn_le] at hchooseQ
      have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
      have hmQ : (0 : ℚ) < m := by exact_mod_cast hm1
      have hch_pos : (0 : ℚ) < (2 * n - 1).choose (n - 1) := by
        exact_mod_cast Nat.choose_pos (by omega : n - 1 ≤ 2 * n - 1)
      field_simp
      push_cast
      nlinarith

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

theorem lt_of_chain {f : ℕ → ℚ} {a b : ℕ} (hab : a < b)
    (h : ∀ j, a ≤ j → j < b → f j < f (j + 1)) : f a < f b := by
  induction b, hab using Nat.le_induction with
  | base => exact h a le_rfl (Nat.lt_succ_self a)
  | succ b hab ih => exact (ih fun j h1 h2 ↦ h j h1 (by omega)).trans (h b (by omega) (by omega))

theorem lt_of_chain_down {f : ℕ → ℚ} {a b : ℕ} (hab : a < b)
    (h : ∀ j, a ≤ j → j < b → f (j + 1) < f j) : f b < f a := by
  induction b, hab using Nat.le_induction with
  | base => exact h a le_rfl (Nat.lt_succ_self a)
  | succ b hab ih => exact (h b (by omega) (by omega)).trans (ih fun j h1 h2 ↦ h j h1 (by omega))

theorem pO_lt_pO_iff_eq {n : ℕ} (_hn : 1 ≤ n) :
    let m := Nat.find (exists_le_two_mul n)
    2 * m * (m + 1) = n ↔ IsSquare (1 + 2 * n) := by
  intro m
  have hm : n ≤ 2 * m * (m + 1) := Nat.find_spec (exists_le_two_mul n)
  have hmin : ∀ k < m, 2 * k * (k + 1) < n := fun k hk ↦
    not_le.mp (Nat.find_min (exists_le_two_mul n) hk)
  constructor
  · intro heq
    refine ⟨2 * m + 1, ?_⟩
    rw [← heq]
    ring
  · rintro ⟨r, hr⟩
    rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have : (t + t) * (t + t) = 4 * (t * t) := by ring
      omega
    · have hnq : n = 2 * t * (t + 1) := by
        have : (2 * t + 1) * (2 * t + 1) = 1 + 2 * (2 * t * (t + 1)) := by ring
        omega
      have hmt : m ≤ t := Nat.find_min' _ (by nlinarith)
      rcases eq_or_lt_of_le hmt with rfl | hlt
      · exact hnq.symm
      · have := hm
        nlinarith

theorem pO_succ_lt_pO_iff {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    pO n (k + 1) < pO n k ↔ n < 2 * k * (k + 1) := by
  have hp := pO_pos hk hkn.le
  have hd : (0 : ℚ) < k * (n + k + 1) := by
    have : (0 : ℚ) < k := by exact_mod_cast hk
    positivity
  rw [← sub_lt_zero, pO_succ_sub n k hk]
  constructor
  · intro h
    by_contra hle
    rw [not_lt] at hle
    have hnum : (0 : ℚ) ≤ ((n : ℚ) - 2 * k * (k + 1)) := by
      have : (2 * k * (k + 1) : ℚ) ≤ n := by exact_mod_cast hle
      linarith
    have hnonneg :
        0 ≤ pO n k * (((n : ℚ) - 2 * k * (k + 1)) / (k * (n + k + 1))) := by positivity
    linarith
  · intro hlt
    have hnum : ((n : ℚ) - 2 * k * (k + 1)) < 0 := by
      have : (n : ℚ) < 2 * k * (k + 1) := by exact_mod_cast hlt
      linarith
    have hneg : ((n : ℚ) - 2 * k * (k + 1)) / (k * (n + k + 1)) < 0 :=
      div_neg_of_neg_of_pos hnum hd
    exact mul_neg_of_pos_of_neg hp hneg

/-- **Theorem 3.12 (unique mode, non-square case).** If `1 + 2n` is not a perfect square,
`probOrderPresOrbits n` is strictly unimodal with unique mode
`m = Nat.find (exists_le_two_mul n)`. -/
theorem theorem_3_12_mode_unique (n : ℕ) (hn : 1 ≤ n) (hns : ¬IsSquare (1 + 2 * n)) :
    let m := Nat.find (exists_le_two_mul n)
    1 ≤ m ∧ m ≤ n ∧
      (∀ k, 1 ≤ k → k < m → probOrderPresOrbits n k < probOrderPresOrbits n (k + 1)) ∧
      (∀ k, m ≤ k → k < n → probOrderPresOrbits n (k + 1) < probOrderPresOrbits n k) ∧
      ∀ k, 1 ≤ k → k ≤ n → k ≠ m → probOrderPresOrbits n k < probOrderPresOrbits n m := by
  intro m
  have hm_prop := theorem_3_12_mode n hn
  dsimp only at hm_prop
  obtain ⟨hm1, hmn, hinc_pO, _⟩ := hm_prop
  have hm_le : n ≤ 2 * m * (m + 1) := Nat.find_spec (exists_le_two_mul n)
  have hne_sq : 2 * m * (m + 1) ≠ n := fun h ↦ hns ((pO_lt_pO_iff_eq hn).mp h)
  have hm_lt : n < 2 * m * (m + 1) := by omega
  have hinc : ∀ k, 1 ≤ k → k < m → probOrderPresOrbits n k < probOrderPresOrbits n (k + 1) := by
    intro k hk hkm
    rw [probOrderPresOrbits_eq_pO n k hk (by omega),
      probOrderPresOrbits_eq_pO n (k + 1) (by omega) (by omega)]
    exact hinc_pO k hk hkm
  have hdec : ∀ k, m ≤ k → k < n → probOrderPresOrbits n (k + 1) < probOrderPresOrbits n k := by
    intro k hmk hkn
    rw [probOrderPresOrbits_eq_pO n (k + 1) (by omega) (by omega),
      probOrderPresOrbits_eq_pO n k (by omega) hkn.le]
    refine (pO_succ_lt_pO_iff (by omega) hkn).mpr ?_
    calc n < 2 * m * (m + 1) := hm_lt
      _ ≤ 2 * k * (k + 1) := by gcongr
  refine ⟨hm1, hmn, hinc, hdec, fun k hk hkn hne ↦ ?_⟩
  rcases lt_trichotomy k m with hlt | rfl | hgt
  · exact lt_of_chain hlt fun j hj1 hj2 ↦ hinc j (by omega) hj2
  · exact absurd rfl hne
  · exact lt_of_chain_down hgt fun j hj1 hj2 ↦ hdec j hj1 (by omega)

/-- **Theorem 3.12 (bimodal, square case).** If `1 + 2n` is a perfect square,
`probOrderPresOrbits n` attains its maximum at the two adjacent modes `m` and `m + 1`,
strictly increasing before `m` and strictly decreasing after `m + 1`. -/
theorem theorem_3_12_mode_bimodal (n : ℕ) (hn : 1 ≤ n) (hsq : IsSquare (1 + 2 * n)) :
    let m := Nat.find (exists_le_two_mul n)
    1 ≤ m ∧ m + 1 ≤ n ∧
      probOrderPresOrbits n (m + 1) = probOrderPresOrbits n m ∧
      (∀ k, 1 ≤ k → k < m → probOrderPresOrbits n k < probOrderPresOrbits n (k + 1)) ∧
      (∀ k, m + 1 ≤ k → k < n → probOrderPresOrbits n (k + 1) < probOrderPresOrbits n k) ∧
      (∀ k, 1 ≤ k → k ≤ n → probOrderPresOrbits n k ≤ probOrderPresOrbits n m) ∧
      (∀ k, 1 ≤ k → k ≤ n → k ≠ m → k ≠ m + 1 →
        probOrderPresOrbits n k < probOrderPresOrbits n m) := by
  intro m
  have hm_prop := theorem_3_12_mode n hn
  dsimp only at hm_prop
  obtain ⟨hm1, _, hinc_pO, hmax_pO⟩ := hm_prop
  have hm_eq : 2 * m * (m + 1) = n := (pO_lt_pO_iff_eq hn).mpr hsq
  have hm1_le : m + 1 ≤ n := by nlinarith
  have heq_m : probOrderPresOrbits n (m + 1) = probOrderPresOrbits n m := by
    rw [probOrderPresOrbits_eq_pO n (m + 1) (by omega) hm1_le,
      probOrderPresOrbits_eq_pO n m hm1 (by omega), ← sub_eq_zero, pO_succ_sub n m hm1]
    have hnum : ((n : ℚ) - 2 * m * (m + 1)) = 0 := by
      have : (2 * m * (m + 1) : ℚ) = n := by exact_mod_cast hm_eq
      linarith
    simp [hnum]
  have hinc : ∀ k, 1 ≤ k → k < m → probOrderPresOrbits n k < probOrderPresOrbits n (k + 1) := by
    intro k hk hkm
    rw [probOrderPresOrbits_eq_pO n k hk (by omega),
      probOrderPresOrbits_eq_pO n (k + 1) (by omega) (by omega)]
    exact hinc_pO k hk hkm
  have hdec :
      ∀ k, m + 1 ≤ k → k < n → probOrderPresOrbits n (k + 1) < probOrderPresOrbits n k := by
    intro k hmk hkn
    rw [probOrderPresOrbits_eq_pO n (k + 1) (by omega) (by omega),
      probOrderPresOrbits_eq_pO n k (by omega) hkn.le]
    refine (pO_succ_lt_pO_iff (by omega) hkn).mpr ?_
    have : 2 * m * (m + 1) < 2 * k * (k + 1) := by nlinarith
    omega
  refine ⟨hm1, hm1_le, heq_m, hinc, hdec, fun k hk hkn ↦ ?_, fun k hk hkn hne1 hne2 ↦ ?_⟩
  · rw [probOrderPresOrbits_eq_pO n k hk hkn, probOrderPresOrbits_eq_pO n m hm1 (by omega)]
    exact hmax_pO k hk hkn
  · rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · exact lt_of_chain hlt fun j hj1 hj2 ↦ hinc j (by omega) hj2
    · have hgt2 : m + 1 < k := by omega
      rw [← heq_m]
      exact lt_of_chain_down hgt2 fun j hj1 hj2 ↦ hdec j hj1 (by omega)

/-- **Theorem 3.12 (counterexample on `𝒪_5`).**
For `n = 5`, `probOrderPresOrbits 5 1 < probOrderPresOrbits 5 2`. -/
theorem theorem_3_12_mode_counterexample_orbits :
    ⌊(Real.sqrt (1 + 2 * 5) - 1) / 2⌋ = 1 ∧ ¬IsSquare (1 + 2 * 5 : ℕ) ∧
      probOrderPresOrbits 5 1 < probOrderPresOrbits 5 2 := by
  have h := theorem_3_12_mode_counterexample
  rw [probOrderPresOrbits_eq_pO 5 1 (by omega) (by omega),
    probOrderPresOrbits_eq_pO 5 2 (by omega) (by omega)]
  exact h

/-- **Theorem 3.12 (minimum at `k = n`).**
For `1 ≤ k ≤ n`, `probOrderPresOrbits n n ≤ probOrderPresOrbits n k`. -/
theorem theorem_3_12_min_at_n (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    probOrderPresOrbits n n ≤ probOrderPresOrbits n k := by
  have hn : 1 ≤ n := by omega
  set m := Nat.find (exists_le_two_mul n)
  have hm_prop := theorem_3_12_mode n hn
  dsimp only at hm_prop
  obtain ⟨hm1, hmn, hinc, _⟩ := hm_prop
  rw [probOrderPresOrbits_eq_pO n n hn le_rfl, probOrderPresOrbits_eq_pO n k hk hkn]
  have hn_le_1 : pO n n ≤ pO n 1 := by
    rw [← probOrderPresOrbits_eq_pO n n hn le_rfl, ← probOrderPresOrbits_eq_pO n 1 le_rfl hn]
    rw [probOrderPresOrbits, probOrderPresOrbits, NO, NO,
      card_orderPres_numOrbits n n hn le_rfl, card_orderPres_numOrbits n 1 le_rfl hn,
      Nat.sub_self, catalanConv_zero_right]
    have h11 := catalanConv_add 1 1 (n - 1)
    simp only [catalanConv_one] at h11
    have hcat_pos : 1 ≤ catalanConv 2 (n - 1) := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, h11, show n - 1 + 1 = n by omega]
      exact Finset.sum_pos' (fun x _ ↦ Nat.zero_le _)
        ⟨0, Finset.mem_range.mpr hn, Nat.mul_pos (catalan_pos 0) (catalan_pos _)⟩
    have hden_pos : (0 : ℚ) < #(orderPres n) := by
      rw [result_1_2 n hn]
      exact_mod_cast Nat.choose_pos (by omega : n - 1 ≤ 2 * n - 1)
    gcongr
  rcases le_total k m with hkm | hmk
  · exact hn_le_1.trans (le_of_chain hk fun j hj1 hj2 ↦ (hinc j (by omega) (by omega)).le)
  · exact le_of_chain_down hkn fun j hj1 hj2 ↦ (pO_succ_le_pO_iff (by omega) hj2).mpr (by
      have hm_le := Nat.find_spec (exists_le_two_mul n)
      calc n ≤ 2 * m * (m + 1) := hm_le
        _ ≤ 2 * j * (j + 1) := by
          have : m ≤ j := by omega
          gcongr)

/-- **Theorem 3.12 (asymptotic).** For fixed `k ≥ 1`, `p(n, k) / (2k / n) → 1` as `n → ∞`. -/
theorem theorem_3_12_asymptotic (k : ℕ) (hk : 1 ≤ k) :
    Filter.Tendsto
      (fun n : ℕ ↦ (probOrderPresOrbits n k : ℝ) / (2 * (k : ℝ) / n))
      Filter.atTop (nhds (1 : ℝ)) := by
  have h1 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds (1 : ℝ)) := by
    have hsub : ∀ n : ℕ, (n : ℝ) / ((n : ℝ) + 1) = 1 - 1 / ((n : ℝ) + 1) := fun n ↦ by
      have : (0 : ℝ) < n + 1 := by positivity
      field_simp; ring
    simp_rw [hsub]
    have hten : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 1))
        Filter.atTop (nhds ((1 : ℝ) - 0)) :=
      tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop
          (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds))
    simpa using hten
  have h2 : ∀ j : ℕ,
      Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1 - j) / ((n : ℝ) + 2 + j))
        Filter.atTop (nhds (1 : ℝ)) := by
    intro j
    have hsub : ∀ n : ℕ, ((n : ℝ) - 1 - j) / ((n : ℝ) + 2 + j) =
        1 - (3 + 2 * (j : ℝ)) / ((n : ℝ) + 2 + j) := fun n ↦ by
      have : (0 : ℝ) < n + 2 + j := by positivity
      field_simp; ring
    simp_rw [hsub]
    have hten : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - (3 + 2 * (j : ℝ)) / ((n : ℝ) + 2 + j))
        Filter.atTop (nhds ((1 : ℝ) - 0)) :=
      tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop
          (Filter.Tendsto.atTop_add
            (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
            tendsto_const_nhds))
    simpa using hten
  have hprod : Filter.Tendsto
      (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) *
        ∏ j ∈ range (k - 1), ((n : ℝ) - 1 - j) / ((n : ℝ) + 2 + j))
      Filter.atTop (nhds (1 : ℝ)) := by
    have hpt : ∀ s : Finset ℕ,
        Filter.Tendsto (fun n : ℕ ↦ ∏ j ∈ s, ((n : ℝ) - 1 - j) / ((n : ℝ) + 2 + j))
          Filter.atTop (nhds (1 : ℝ)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]
        simpa using (h2 a).mul ih
    simpa using h1.mul (hpt (range (k - 1)))
  refine hprod.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨k, fun n hn ↦ ?_⟩
  rw [probOrderPresOrbits_eq_pO n k hk hn, pO_def]
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel, prod_range_succ']
  push_cast
  have hk_pos : (0 : ℝ) < k' + 1 := by positivity
  have hn_pos : (0 : ℝ) < n := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have hden0 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hden1 : (∏ x ∈ range k', ((n : ℝ) + 1 + (↑x + 1))) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ ↦ by positivity
  have hprod_eq : ∏ j ∈ range k', ((n : ℝ) - 1 - j) / ((n : ℝ) + 2 + j) =
      (∏ j ∈ range k', ((n : ℝ) - 1 - j)) / ∏ j ∈ range k', ((n : ℝ) + 2 + j) := by
    simp [Finset.prod_div_distrib]
  have hden_eq : (∏ x ∈ range k', ((n : ℝ) + 1 + (↑x + 1))) =
      ∏ j ∈ range k', ((n : ℝ) + 2 + j) := by
    refine prod_congr rfl fun j _ ↦ ?_
    ring
  rw [hprod_eq, hden_eq]
  have hden2 : (∏ j ∈ range k', ((n : ℝ) + 2 + j)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ ↦ by positivity
  field_simp
  ring

end Papers.arxiv_2611_15369
