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
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Fintype.Vector
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Positivity

/-!
# Combinatorial preliminaries (Results 1.1 and 1.3)

Section 1 of Higgins, *Combinatorial results for semigroups of order-preserving mappings*:

- `result_1_1_i`: **Result 1.1 (i)**, Vandermonde's identity
  `∑ k ≤ r, C(a, k) * C(b, r - k) = C(a + b, r)`.
- `result_1_1_ii`: **Result 1.1 (ii)**, the hockey-stick identity
  `∑ k ≤ m, C(k + r, r) = C(m + r + 1, r + 1)`.
- `result_1_3`: **Result 1.3**, the reflection principle for lattice paths: for `1 ≤ k ≤ b` and
  `b ≤ a + k`, the number of `(a, b)`-paths staying strictly below height `k` is
  `C(a + b, b) - C(a + b, b - k)`.
-/

public section

open Finset

namespace Papers.arxiv_2611_15369

/-- **Result 1.1 (i).** Vandermonde's identity:
`∑ k ∈ range (r + 1), a.choose k * b.choose (r - k) = (a + b).choose r`. -/
theorem result_1_1_i (a b r : ℕ) :
    ∑ k ∈ range (r + 1), a.choose k * b.choose (r - k) = (a + b).choose r := by
  rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ a.choose i * b.choose j) r,
    ← Nat.add_choose_eq]

/-- **Result 1.1 (ii).** Hockey-stick identity:
`∑ k ∈ range (m + 1), (k + r).choose r = (m + r + 1).choose (r + 1)`. -/
theorem result_1_1_ii (m r : ℕ) :
    ∑ k ∈ range (m + 1), (k + r).choose r = (m + r + 1).choose (r + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, show m + 1 + r = m + r + 1 by omega,
      add_comm ((m + r + 1).choose (r + 1)), Nat.choose_succ_succ (m + r + 1) r]

/-! ### Reflection principle (Result 1.3) -/

/-- Net height `#{true} - #{false}` of a `Bool` path (`true` = `+1`, `false` = `-1`). -/
def pathHeight (l : List Bool) : ℤ := (l.count true : ℤ) - (l.count false : ℤ)

theorem pathHeight_nil : pathHeight [] = 0 := by simp [pathHeight]

theorem pathHeight_take_zero (l : List Bool) : pathHeight (l.take 0) = 0 := by
  simp [pathHeight]

theorem pathHeight_take_length (l : List Bool) : pathHeight (l.take l.length) = pathHeight l := by
  rw [List.take_length]

theorem pathHeight_take_succ {l : List Bool} {i : ℕ} (hi : i < l.length) :
    pathHeight (l.take (i + 1)) = pathHeight (l.take i) + if l[i] then 1 else -1 := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
  simp only [pathHeight, List.count_append, List.count_singleton]
  cases l[i] <;> simp <;> omega

theorem list_bool_length_eq (l : List Bool) : l.length = l.count false + l.count true := by
  induction l with
  | nil => simp
  | cons a t ih => cases a <;> simp <;> omega

theorem exists_first_hit_of_le {l : List Bool} {t : ℤ} (ht : 0 < t)
    (h : ∃ m ≤ l.length, t ≤ pathHeight (l.take m)) :
    ∃ m ≤ l.length, pathHeight (l.take m) = t ∧ ∀ j < m, pathHeight (l.take j) < t := by
  classical
  let m₀ := Nat.find h
  have hm₀ : m₀ ≤ l.length ∧ t ≤ pathHeight (l.take m₀) := Nat.find_spec h
  have hmin : ∀ j < m₀, ¬(j ≤ l.length ∧ t ≤ pathHeight (l.take j)) :=
    fun j hj ↦ Nat.find_min h hj
  have hm₀_pos : 0 < m₀ := by
    by_contra h0
    have heq : m₀ = 0 := by omega
    rw [heq, pathHeight_take_zero] at hm₀
    omega
  rcases Nat.exists_eq_succ_of_ne_zero hm₀_pos.ne' with ⟨p, hp⟩
  have hp_lt : pathHeight (l.take p) < t := by
    by_contra hle
    exact hmin p (by omega) ⟨by omega, not_lt.mp hle⟩
  have hstep := pathHeight_take_succ (by omega : p < l.length)
  have hm₀_ge : t ≤ pathHeight (l.take (p + 1)) := by
    rw [← Nat.succ_eq_add_one, ← hp]; exact hm₀.2
  have heq : pathHeight (l.take (p + 1)) = t := by
    cases hval : l[p] <;> simp only [hval] at hstep <;> omega
  refine ⟨p + 1, by omega, heq, fun j hj ↦ ?_⟩
  by_contra hge
  exact hmin j (by omega) ⟨by omega, not_lt.mp hge⟩

theorem exists_first_hit_neg {l : List Bool} {k : ℤ} (hk : 0 < k)
    (h : ∃ m ≤ l.length, pathHeight (l.take m) ≤ -k) :
    ∃ m ≤ l.length, pathHeight (l.take m) = -k ∧ ∀ j < m, -k < pathHeight (l.take j) := by
  classical
  let m₀ := Nat.find h
  have hm₀ : m₀ ≤ l.length ∧ pathHeight (l.take m₀) ≤ -k := Nat.find_spec h
  have hmin : ∀ j < m₀, ¬(j ≤ l.length ∧ pathHeight (l.take j) ≤ -k) :=
    fun j hj ↦ Nat.find_min h hj
  have hm₀_pos : 0 < m₀ := by
    by_contra h0
    have heq : m₀ = 0 := by omega
    rw [heq, pathHeight_take_zero] at hm₀
    omega
  rcases Nat.exists_eq_succ_of_ne_zero hm₀_pos.ne' with ⟨p, hp⟩
  have hp_gt : -k < pathHeight (l.take p) := by
    by_contra hle
    exact hmin p (by omega) ⟨by omega, not_lt.mp hle⟩
  have hstep := pathHeight_take_succ (by omega : p < l.length)
  have hm₀_le : pathHeight (l.take (p + 1)) ≤ -k := by
    rw [← Nat.succ_eq_add_one, ← hp]; exact hm₀.2
  have heq : pathHeight (l.take (p + 1)) = -k := by
    cases hval : l[p] <;> simp only [hval] at hstep <;> omega
  refine ⟨p + 1, by omega, heq, fun j hj ↦ ?_⟩
  by_contra hle
  exact hmin j (by omega) ⟨by omega, not_lt.mp hle⟩

/-- Reflect the prefix of length `m` of a `Bool` list. -/
def reflectPrefix (m : ℕ) (l : List Bool) : List Bool := (l.take m).map Bool.not ++ l.drop m

theorem reflectPrefix_length (m : ℕ) (l : List Bool) : (reflectPrefix m l).length = l.length := by
  simp only [reflectPrefix, List.length_append, List.length_map, List.length_take, List.length_drop]
  omega

theorem reflectPrefix_take_le {m j : ℕ} (hjm : j ≤ m) (l : List Bool) :
    (reflectPrefix m l).take j = (l.take j).map Bool.not := by
  by_cases hml : m ≤ l.length
  · rw [reflectPrefix, List.take_append_of_le_length (by simp; omega), ← List.map_take,
      List.take_take, Nat.min_eq_left hjm]
  · have h1 : l.take m = l := List.take_of_length_le (by omega)
    have h2 : l.drop m = [] := List.drop_of_length_le (by omega)
    rw [reflectPrefix, h1, h2, List.append_nil, List.map_take]

theorem pathHeight_map_not (l : List Bool) : pathHeight (l.map Bool.not) = -pathHeight l := by
  simp only [pathHeight]
  have h1 : (l.map Bool.not).count true = l.count false := by
    induction l with
    | nil => simp
    | cons a t ih => cases a <;> simp [ih]
  have h2 : (l.map Bool.not).count false = l.count true := by
    clear h1
    induction l with
    | nil => simp
    | cons a t ih' => cases a <;> simp [ih']
  rw [h1, h2]
  omega

theorem reflectPrefix_count_true {l : List Bool} {m : ℕ} {k : ℤ}
    (hh : pathHeight (l.take m) = k) :
    ((reflectPrefix m l).count true : ℤ) = (l.count true : ℤ) - k := by
  rw [reflectPrefix, List.count_append]
  have h1 : ((l.take m).map Bool.not).count true = (l.take m).count false := by
    induction l.take m with
    | nil => simp
    | cons a t ih => cases a <;> simp [ih]
  have h2 : l.count true = (l.take m).count true + (l.drop m).count true := by
    conv_lhs => rw [← List.take_append_drop m l, List.count_append]
  simp only [pathHeight] at hh
  omega

theorem reflectPrefix_reflectPrefix (m : ℕ) (l : List Bool) :
    reflectPrefix m (reflectPrefix m l) = l := by
  have hnot : Bool.not ∘ Bool.not = id := by funext b; cases b <;> rfl
  by_cases hml : m ≤ l.length
  · have hm : ((l.take m).map Bool.not).length = m := by simp; omega
    rw [reflectPrefix, reflectPrefix, List.take_append_of_le_length hm.symm.le,
      List.take_of_length_le hm.le, List.drop_append_of_le_length hm.symm.le,
      List.drop_of_length_le hm.le, List.nil_append, List.map_map, hnot, List.map_id,
      List.take_append_drop]
  · have h1 : l.take m = l := List.take_of_length_le (by omega)
    have h2 : l.drop m = [] := List.drop_of_length_le (by omega)
    have hm : (l.map Bool.not).length ≤ m := by simp; omega
    rw [reflectPrefix, reflectPrefix, h1, h2, List.append_nil, List.take_of_length_le hm,
      List.drop_of_length_le hm, List.append_nil, List.map_map, hnot, List.map_id]

/-- The `Finset` of `Bool` lists of length `n` with `b` `true` entries. -/
def pathsFinset (n b : ℕ) : Finset (List Bool) :=
  ((univ : Finset (List.Vector Bool n)).image List.Vector.toList).filter (fun l ↦ l.count true = b)

theorem mem_pathsFinset {n b : ℕ} {l : List Bool} :
    l ∈ pathsFinset n b ↔ l.length = n ∧ l.count true = b := by
  simp only [pathsFinset, mem_filter, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨v, -, rfl⟩, hv⟩
    exact ⟨v.prop, hv⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨⟨l, h1⟩, rfl⟩, h2⟩

theorem card_filter_list_eq_count {l : List Bool} :
    #{i : Fin l.length | l[i] = true} = l.count true := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [card_filter]
    have hsum : (∑ i : Fin (a :: t).length, if (a :: t)[i] = true then 1 else 0) =
        (∑ i : Fin (t.length + 1), if (a :: t)[i.1] = true then 1 else 0) :=
      Fintype.sum_equiv (finCongr List.length_cons) _ _ fun _ ↦ rfl
    rw [hsum, Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
      List.count_cons, ← ih, card_filter]
    cases a <;> simp [Nat.add_comm]

theorem count_ofFn_decide {n : ℕ} (s : Finset (Fin n)) :
    (List.ofFn fun i : Fin n ↦ decide (i ∈ s)).count true = #s := by
  rw [← card_filter_list_eq_count]
  have hlen : (List.ofFn fun i : Fin n ↦ decide (i ∈ s)).length = n := List.length_ofFn
  refine card_nbij' (fun i ↦ Fin.cast hlen i) (fun i ↦ Fin.cast hlen.symm i)
    (fun i hi ↦ ?_) (fun i hi ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · simp only [mem_coe, mem_filter, mem_univ, true_and] at hi ⊢
    simpa [List.getElem_ofFn, Fin.cast] using hi
  · simp only [mem_coe, mem_filter, mem_univ, true_and] at hi ⊢
    simpa [List.getElem_ofFn, Fin.cast] using hi

theorem card_pathsFinset (n b : ℕ) : #(pathsFinset n b) = n.choose b := by
  have h1 : #(powersetCard b (univ : Finset (Fin n))) = n.choose b := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  rw [← h1]
  refine card_nbij' (fun l ↦ univ.filter fun i : Fin n ↦ l[i.1]? = some true)
    (fun s ↦ List.ofFn fun i : Fin n ↦ decide (i ∈ s)) (fun l hl ↦ ?_) (fun s hs ↦ ?_)
    (fun l hl ↦ ?_) (fun s hs ↦ ?_)
  · simp only [mem_coe, mem_pathsFinset] at hl
    obtain ⟨hlen, rfl⟩ := hl
    simp only [mem_coe, mem_powersetCard, subset_univ, true_and]
    rw [← card_filter_list_eq_count]
    refine card_nbij' (fun i ↦ ⟨i.1, hlen ▸ i.2⟩) (fun i ↦ ⟨i.1, hlen.symm ▸ i.2⟩)
      (fun i hi ↦ ?_) (fun i hi ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    · simp only [mem_coe, mem_filter, mem_univ, true_and] at hi ⊢
      rw [List.getElem?_eq_getElem (hlen ▸ i.2)] at hi
      exact Option.some_inj.mp hi
    · simp only [mem_coe, mem_filter, mem_univ, true_and] at hi ⊢
      rw [List.getElem?_eq_getElem i.2]
      exact congrArg some hi
  · simp only [mem_coe, mem_powersetCard, subset_univ, true_and] at hs
    simp only [mem_coe, mem_pathsFinset, List.length_ofFn, true_and, count_ofFn_decide, hs]
  · simp only [mem_coe, mem_pathsFinset] at hl
    obtain ⟨hlen, -⟩ := hl
    refine List.ext_get (by simp [hlen]) fun i h1 h2 ↦ ?_
    simp only [List.get_eq_getElem, List.getElem_ofFn, mem_filter, mem_univ, true_and,
      List.getElem?_eq_getElem h2, Option.some.injEq]
    cases l[i] <;> rfl
  · ext i
    simp

/-- **Result 1.3 (reflection principle).** For `1 ≤ k ≤ b` and `b ≤ a + k`, the number of
`(a, b)`-paths (`a` `false` steps, `b` `true` steps) that stay strictly below height `k` at every
prefix is `C(a + b, b) - C(a + b, b - k)`. -/
theorem result_1_3 (a b k : ℕ) (hk : 1 ≤ k) (hkb : k ≤ b) (hba : b ≤ a + k) :
    #{l ∈ pathsFinset (a + b) b | ∀ m ≤ a + b, pathHeight (l.take m) < k} =
      (a + b).choose b - (a + b).choose (b - k) := by
  classical
  have hdisj :
      Disjoint {l ∈ pathsFinset (a + b) b | ∀ m ≤ a + b, pathHeight (l.take m) < k}
        {l ∈ pathsFinset (a + b) b | ∃ m ≤ a + b, (k : ℤ) ≤ pathHeight (l.take m)} := by
    rw [disjoint_left]
    intro l h1 h2
    simp only [mem_filter] at h1 h2
    obtain ⟨m, hm, hge⟩ := h2.2
    exact absurd (h1.2 m hm) (not_lt.mpr hge)
  have hunion :
      {l ∈ pathsFinset (a + b) b | ∀ m ≤ a + b, pathHeight (l.take m) < k} ∪
        {l ∈ pathsFinset (a + b) b | ∃ m ≤ a + b, (k : ℤ) ≤ pathHeight (l.take m)} =
      pathsFinset (a + b) b := by
    ext l
    simp only [mem_union, mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hl
      by_cases hex : ∃ m ≤ a + b, (k : ℤ) ≤ pathHeight (l.take m)
      · exact Or.inr ⟨hl, hex⟩
      · push Not at hex
        exact Or.inl ⟨hl, hex⟩
  have hcard_sum :
      #{l ∈ pathsFinset (a + b) b | ∀ m ≤ a + b, pathHeight (l.take m) < k} +
        #{l ∈ pathsFinset (a + b) b | ∃ m ≤ a + b, (k : ℤ) ≤ pathHeight (l.take m)} =
      (a + b).choose b := by
    rw [← card_union_of_disjoint hdisj, hunion, card_pathsFinset]
  have hbad :
      #{l ∈ pathsFinset (a + b) b | ∃ m ≤ a + b, (k : ℤ) ≤ pathHeight (l.take m)} =
        (a + b).choose (b - k) := by
    rw [← card_pathsFinset (a + b) (b - k)]
    have hk_pos : (0 : ℤ) < k := by exact_mod_cast hk
    let f : List Bool → List Bool := fun l ↦
      if h : ∃ m ≤ l.length, (k : ℤ) ≤ pathHeight (l.take m) then
        reflectPrefix (Nat.find h) l
      else l
    let g : List Bool → List Bool := fun l ↦
      if h : ∃ m ≤ l.length, pathHeight (l.take m) ≤ -(k : ℤ) then
        reflectPrefix (Nat.find h) l
      else l
    refine card_nbij' f g (fun l hl ↦ ?_) (fun l' hl' ↦ ?_) (fun l hl ↦ ?_) (fun l' hl' ↦ ?_)
    · simp only [mem_coe, mem_filter, mem_pathsFinset] at hl
      obtain ⟨⟨hlen, hcnt⟩, hex⟩ := hl
      have hex' : ∃ m ≤ l.length, (k : ℤ) ≤ pathHeight (l.take m) := by
        obtain ⟨m, hm, hle⟩ := hex; exact ⟨m, hlen ▸ hm, hle⟩
      obtain ⟨p, hp_le, hp_eq, hp_min⟩ := exists_first_hit_of_le hk_pos hex'
      set m₀ := Nat.find hex'
      have hm₀_eq_p : m₀ = p := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact absurd (Nat.find_spec hex').2 (not_le.mpr (hp_min m₀ h))
        · exact absurd hp_eq (ne_of_lt (by
            by_contra hle; exact Nat.find_min hex' h ⟨hp_le, not_lt.mp hle⟩))
      have hm₀_eq : pathHeight (l.take m₀) = k := hm₀_eq_p ▸ hp_eq
      have hf : f l = reflectPrefix m₀ l := by simp [f, hex']; rfl
      rw [hf]
      simp only [mem_coe, mem_pathsFinset, reflectPrefix_length, hlen, true_and]
      have hc := reflectPrefix_count_true hm₀_eq
      rw [hcnt] at hc
      omega
    · simp only [mem_coe, mem_pathsFinset] at hl'
      obtain ⟨hlen, hcnt⟩ := hl'
      have htot : pathHeight l' ≤ -(k : ℤ) := by
        have hlen' := list_bool_length_eq l'
        simp only [pathHeight]
        omega
      have hex' : ∃ m ≤ l'.length, pathHeight (l'.take m) ≤ -(k : ℤ) :=
        ⟨l'.length, le_rfl, by rwa [pathHeight_take_length]⟩
      obtain ⟨p, hp_le, hp_eq, hp_min⟩ := exists_first_hit_neg hk_pos hex'
      set m₀ := Nat.find hex'
      have hm₀_eq_p : m₀ = p := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact absurd (Nat.find_spec hex').2 (not_le.mpr (hp_min m₀ h))
        · exact absurd hp_eq (ne_of_gt (by
            by_contra hle; exact Nat.find_min hex' h ⟨hp_le, not_lt.mp hle⟩))
      have hm₀_eq : pathHeight (l'.take m₀) = -(k : ℤ) := hm₀_eq_p ▸ hp_eq
      have hg : g l' = reflectPrefix m₀ l' := by simp [g, hex']; rfl
      rw [hg]
      simp only [mem_coe, mem_filter, mem_pathsFinset]
      refine ⟨⟨by rw [reflectPrefix_length, hlen], ?_⟩, m₀, hlen ▸ (Nat.find_spec hex').1, ?_⟩
      · have hc := reflectPrefix_count_true hm₀_eq
        rw [hcnt] at hc
        omega
      · rw [reflectPrefix_take_le le_rfl, pathHeight_map_not, hm₀_eq]
        omega
    · simp only [mem_coe, mem_filter, mem_pathsFinset] at hl
      obtain ⟨⟨hlen, -⟩, hex⟩ := hl
      have hex' : ∃ m ≤ l.length, (k : ℤ) ≤ pathHeight (l.take m) := by
        obtain ⟨m, hm, hle⟩ := hex; exact ⟨m, hlen ▸ hm, hle⟩
      obtain ⟨p, hp_le, hp_eq, hp_min⟩ := exists_first_hit_of_le hk_pos hex'
      set m₀ := Nat.find hex'
      have hm₀_eq_p : m₀ = p := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact absurd (Nat.find_spec hex').2 (not_le.mpr (hp_min m₀ h))
        · exact absurd hp_eq (ne_of_lt (by
            by_contra hle; exact Nat.find_min hex' h ⟨hp_le, not_lt.mp hle⟩))
      have hm₀_eq : pathHeight (l.take m₀) = k := hm₀_eq_p ▸ hp_eq
      have hm₀_min : ∀ j < m₀, pathHeight (l.take j) < k := fun j hj ↦ hp_min j (hm₀_eq_p ▸ hj)
      have hex_g : ∃ m ≤ (reflectPrefix m₀ l).length,
          pathHeight ((reflectPrefix m₀ l).take m) ≤ -(k : ℤ) := by
        refine ⟨m₀, by rw [reflectPrefix_length]; exact (Nat.find_spec hex').1, ?_⟩
        rw [reflectPrefix_take_le le_rfl, pathHeight_map_not, hm₀_eq]
      have hg_find : Nat.find hex_g = m₀ := by
        refine le_antisymm (Nat.find_le ?_) ?_
        · rw [reflectPrefix_take_le le_rfl, pathHeight_map_not, hm₀_eq]
          exact ⟨by rw [reflectPrefix_length]; exact (Nat.find_spec hex').1, le_rfl⟩
        · by_contra hlt
          have hj := Nat.find_spec hex_g
          have hj_lt : Nat.find hex_g < m₀ := lt_of_not_ge hlt
          rw [reflectPrefix_take_le hj_lt.le, pathHeight_map_not] at hj
          have := hm₀_min (Nat.find hex_g) hj_lt
          omega
      change g (f l) = l
      have hf : f l = reflectPrefix m₀ l := by simp [f, hex']; rfl
      have hg : g (reflectPrefix m₀ l) = reflectPrefix (Nat.find hex_g) (reflectPrefix m₀ l) := by
        simp [g, hex_g]
      rw [hf, hg, hg_find, reflectPrefix_reflectPrefix]
    · simp only [mem_coe, mem_pathsFinset] at hl'
      obtain ⟨hlen, hcnt⟩ := hl'
      have htot : pathHeight l' ≤ -(k : ℤ) := by
        have hlen' := list_bool_length_eq l'
        simp only [pathHeight]
        omega
      have hex' : ∃ m ≤ l'.length, pathHeight (l'.take m) ≤ -(k : ℤ) :=
        ⟨l'.length, le_rfl, by rwa [pathHeight_take_length]⟩
      obtain ⟨p, hp_le, hp_eq, hp_min⟩ := exists_first_hit_neg hk_pos hex'
      set m₀ := Nat.find hex'
      have hm₀_eq_p : m₀ = p := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact absurd (Nat.find_spec hex').2 (not_le.mpr (hp_min m₀ h))
        · exact absurd hp_eq (ne_of_gt (by
            by_contra hle; exact Nat.find_min hex' h ⟨hp_le, not_lt.mp hle⟩))
      have hm₀_eq : pathHeight (l'.take m₀) = -(k : ℤ) := hm₀_eq_p ▸ hp_eq
      have hm₀_min : ∀ j < m₀, -(k : ℤ) < pathHeight (l'.take j) :=
        fun j hj ↦ hp_min j (hm₀_eq_p ▸ hj)
      have hex_f : ∃ m ≤ (reflectPrefix m₀ l').length,
          (k : ℤ) ≤ pathHeight ((reflectPrefix m₀ l').take m) := by
        refine ⟨m₀, by rw [reflectPrefix_length]; exact (Nat.find_spec hex').1, ?_⟩
        rw [reflectPrefix_take_le le_rfl, pathHeight_map_not, hm₀_eq]
        omega
      have hf_find : Nat.find hex_f = m₀ := by
        refine le_antisymm (Nat.find_le ?_) ?_
        · rw [reflectPrefix_take_le le_rfl, pathHeight_map_not, hm₀_eq]
          exact ⟨by rw [reflectPrefix_length]; exact (Nat.find_spec hex').1, by omega⟩
        · by_contra hlt
          have hj := Nat.find_spec hex_f
          have hj_lt : Nat.find hex_f < m₀ := lt_of_not_ge hlt
          rw [reflectPrefix_take_le hj_lt.le, pathHeight_map_not] at hj
          have := hm₀_min (Nat.find hex_f) hj_lt
          omega
      change f (g l') = l'
      have hg : g l' = reflectPrefix m₀ l' := by simp [g, hex']; rfl
      have hf : f (reflectPrefix m₀ l') = reflectPrefix (Nat.find hex_f) (reflectPrefix m₀ l') := by
        simp [f, hex_f]
      rw [hg, hf, hf_find, reflectPrefix_reflectPrefix]
  omega

/-! ### Catalan convolutions and ballot numbers -/

/-- The `r`-fold convolution of Catalan numbers at `m`:
`∑_{i₁ + ... + iᵣ = m} C_{i₁} ⋯ C_{iᵣ}`. -/
def catalanConv : ℕ → ℕ → ℕ
  | 0, m => if m = 0 then 1 else 0
  | r + 1, m => ∑ i ∈ range (m + 1), catalan i * catalanConv r (m - i)

theorem catalanConv_zero_right (r : ℕ) : catalanConv r 0 = 1 := by
  induction r with
  | zero => simp [catalanConv]
  | succ r ih => simp [catalanConv, ih]

theorem catalanConv_one (m : ℕ) : catalanConv 1 m = catalan m := by
  simp only [catalanConv]
  rw [sum_eq_single m]
  · simp
  · intro b _ hb
    have h0 : m - b ≠ 0 := by
      intro h
      have : b ∈ range (m + 1) := ‹_›
      simp only [mem_range] at this
      omega
    simp [h0]
  · simp

theorem catalanConv_add (r s m : ℕ) :
    catalanConv (r + s) m = ∑ i ∈ range (m + 1), catalanConv r i * catalanConv s (m - i) := by
  induction r generalizing m with
  | zero => simp [catalanConv]
  | succ r ih =>
    rw [Nat.succ_add, catalanConv]
    simp_rw [ih]
    have h1 : (∑ i ∈ range (m + 1), catalan i *
        ∑ j ∈ range (m - i + 1), catalanConv r j * catalanConv s (m - i - j)) =
        ∑ i ∈ range (m + 1), ∑ j ∈ range (m - i + 1),
          catalan i * catalanConv r j * catalanConv s (m - (i + j)) := by
      refine sum_congr rfl fun i _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [mul_assoc, Nat.sub_sub]
    have h2 : (∑ i ∈ range (m + 1),
        catalanConv (r + 1) i * catalanConv s (m - i)) =
        ∑ i ∈ range (m + 1), ∑ x ∈ range (i + 1),
          catalan x * catalanConv r (i - x) * catalanConv s (m - i) := by
      refine sum_congr rfl fun i _ ↦ ?_
      rw [catalanConv, sum_mul]
    have hL := Finset.sum_sigma' (range (m + 1)) (fun i ↦ range (m - i + 1))
      (fun i j ↦ catalan i * catalanConv r j * catalanConv s (m - (i + j)))
    have hR := Finset.sum_sigma' (range (m + 1)) (fun i ↦ range (i + 1))
      (fun i x ↦ catalan x * catalanConv r (i - x) * catalanConv s (m - i))
    rw [h1, h2, hL, hR]
    refine Finset.sum_nbij' (M := ℕ)
      (s := (range (m + 1)).sigma fun i ↦ range (m - i + 1))
      (t := (range (m + 1)).sigma fun i ↦ range (i + 1))
      (fun p ↦ (⟨p.1 + p.2, p.1⟩ : (i : ℕ) × ℕ))
      (fun q ↦ (⟨q.2, q.1 - q.2⟩ : (i : ℕ) × ℕ))
      (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p _ ↦ by simp)
    · simp only [mem_sigma, mem_range] at hp ⊢
      omega
    · simp only [mem_sigma, mem_range] at hq ⊢
      omega
    · simp
    · simp only [mem_sigma, mem_range] at hq
      ext <;> simp; omega

theorem catalanConv_succ_succ (r m : ℕ) :
    catalanConv (r + 2) (m + 1) = catalanConv (r + 1) (m + 1) + catalanConv (r + 3) m := by
  have hL : catalanConv (r + 2) (m + 1) =
      ∑ i ∈ range (m + 2), catalan i * catalanConv (r + 1) (m + 1 - i) := rfl
  rw [hL, sum_range_succ']
  simp only [catalan_zero, one_mul, Nat.sub_zero]
  rw [add_comm]
  congr 1
  have hC : ∀ i ∈ range (m + 1), catalan (i + 1) =
      ∑ j ∈ range (i + 1), catalan j * catalan (i - j) := fun i _ ↦ by
    rw [catalan_succ, Fin.sum_univ_eq_sum_range (fun j ↦ catalan j * catalan (i - j))]
  calc (∑ i ∈ range (m + 1), catalan (i + 1) * catalanConv (r + 1) (m + 1 - (i + 1)))
      = ∑ i ∈ range (m + 1),
          (∑ j ∈ range (i + 1), catalan j * catalan (i - j)) * catalanConv (r + 1) (m - i) := by
        refine sum_congr rfl fun i hi ↦ ?_
        rw [hC i hi, Nat.succ_sub_succ]
    _ = ∑ i ∈ range (m + 1), catalanConv 2 i * catalanConv (r + 1) (m - i) := by
        refine sum_congr rfl fun i _ ↦ ?_
        congr 1
        rw [show (2 : ℕ) = 1 + 1 by rfl, catalanConv_add]
        simp [catalanConv_one]
    _ = catalanConv (2 + (r + 1)) m := (catalanConv_add 2 (r + 1) m).symm
    _ = catalanConv (r + 3) m := by ring_nf

theorem choose_le_choose_succ (N k : ℕ) (hk : 2 * k + 1 ≤ N) :
    N.choose k ≤ N.choose (k + 1) := by
  have h := Nat.choose_succ_right_eq N k
  have hle : k + 1 ≤ N - k := by omega
  have hmul : (k + 1) * N.choose k ≤ (k + 1) * N.choose (k + 1) := by
    calc (k + 1) * N.choose k ≤ (N - k) * N.choose k := Nat.mul_le_mul_right _ hle
      _ = (k + 1) * N.choose (k + 1) := by linarith
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

theorem succ_mul_choose_eq' (N k : ℕ) :
    (N + 1) * N.choose k = (k + 1) * (N + 1).choose (k + 1) := by
  induction N generalizing k with
  | zero =>
    rcases k with _ | k
    · simp
    · simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 1 + 1)]
  | succ N ih =>
    rcases k with _ | k
    · simp
    · have h1 := ih k
      have h2 := ih (k + 1)
      have hc1 : (N + 1).choose (k + 1) = N.choose k + N.choose (k + 1) :=
        Nat.choose_succ_succ N k
      have hc2 : (N + 2).choose (k + 2) = (N + 1).choose (k + 1) + (N + 1).choose (k + 2) :=
        Nat.choose_succ_succ (N + 1) (k + 1)
      calc (N + 2) * (N + 1).choose (k + 1)
          = (N + 1) * N.choose k + (N + 1) * N.choose (k + 1) +
              (N.choose k + N.choose (k + 1)) := by rw [hc1]; ring
        _ = (k + 1) * (N + 1).choose (k + 1) + (k + 2) * (N + 1).choose (k + 2) +
              (N + 1).choose (k + 1) := by rw [h1, h2, hc1]
        _ = (k + 2) * (N + 2).choose (k + 2) := by rw [hc2]; ring

/-- Ballot numbers `C(2m + r, m) - C(2m + r, m - 1)` (with `m = 0 ↦ 1`). -/
def ballotNum (r m : ℕ) : ℕ :=
  match m with
  | 0 => 1
  | m + 1 => (2 * (m + 1) + r).choose (m + 1) - (2 * (m + 1) + r).choose m

theorem ballotNum_succ_succ (r m : ℕ) :
    ballotNum (r + 1) (m + 1) = ballotNum r (m + 1) + ballotNum (r + 2) m := by
  rcases m with _ | m
  · simp [ballotNum]
    omega
  · simp only [ballotNum]
    have h1 : (2 * (m + 2) + (r + 1)).choose (m + 2) =
        (2 * (m + 2) + r).choose (m + 2) + (2 * (m + 2) + r).choose (m + 1) := by
      rw [show 2 * (m + 2) + (r + 1) = (2 * (m + 2) + r) + 1 by omega,
        Nat.choose_succ_succ, add_comm]
    have h2 : (2 * (m + 2) + (r + 1)).choose (m + 1) =
        (2 * (m + 2) + r).choose (m + 1) + (2 * (m + 2) + r).choose m := by
      rw [show 2 * (m + 2) + (r + 1) = (2 * (m + 2) + r) + 1 by omega,
        Nat.choose_succ_succ, add_comm]
    have hle1 : (2 * (m + 2) + r).choose (m + 1) ≤ (2 * (m + 2) + r).choose (m + 2) :=
      choose_le_choose_succ _ _ (by omega)
    have hle2 : (2 * (m + 2) + r).choose m ≤ (2 * (m + 2) + r).choose (m + 1) :=
      choose_le_choose_succ _ _ (by omega)
    rw [show m + 1 + 1 = m + 2 by omega, h1, h2,
      show 2 * (m + 1) + (r + 2) = 2 * (m + 2) + r by omega]
    omega

theorem catalanConv_eq_ballotNum (r m : ℕ) : catalanConv (r + 1) m = ballotNum r m := by
  have h : ∀ N r m : ℕ, 2 * m + r = N → catalanConv (r + 1) m = ballotNum r m := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      rintro r m rfl
      rcases m with _ | m
      · simp [catalanConv_zero_right, ballotNum]
      · rcases r with _ | r
        · rw [catalanConv_one]
          simp only [ballotNum, Nat.add_zero]
          have hcat : (m + 2) * catalan (m + 1) = (2 * (m + 1)).choose (m + 1) := by
            simpa [Nat.centralBinom_eq_two_mul_choose] using
              succ_mul_catalan_eq_centralBinom (m + 1)
          have hch : (m + 2) * (2 * (m + 1)).choose m = (m + 1) * (2 * (m + 1)).choose (m + 1) := by
            have := Nat.choose_succ_right_eq (2 * (m + 1)) m
            rw [show 2 * (m + 1) - m = m + 2 by omega] at this
            linarith
          have hle : (2 * (m + 1)).choose m ≤ (2 * (m + 1)).choose (m + 1) :=
            choose_le_choose_succ _ _ (by omega)
          apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < m + 2)
          zify [hle]
          have hcat' : ((m : ℤ) + 2) * catalan (m + 1) = (2 * (m + 1)).choose (m + 1) := by
            exact_mod_cast hcat
          have hch' : ((m : ℤ) + 2) * (2 * (m + 1)).choose m =
              ((m : ℤ) + 1) * (2 * (m + 1)).choose (m + 1) := by
            exact_mod_cast hch
          linarith
        · rw [catalanConv_succ_succ, ballotNum_succ_succ]
          rw [ih (2 * (m + 1) + r) (by omega) r (m + 1) rfl,
            ih (2 * m + (r + 2)) (by omega) (r + 2) m (by omega)]
  exact h (2 * m + r) r m rfl

theorem mul_ballotNum (r m : ℕ) :
    (2 * m + r + 1) * ballotNum r m = (r + 1) * (2 * m + r + 1).choose m := by
  rcases m with _ | k
  · simp [ballotNum]
  · simp only [ballotNum]
    set N := 2 * (k + 1) + r
    have h1 : (k + 1) * N.choose (k + 1) = (k + r + 2) * N.choose k := by
      have := Nat.choose_succ_right_eq N k
      rw [show N - k = k + r + 2 by omega] at this
      linarith
    have h2 : (N + 1) * N.choose k = (k + 1) * (N + 1).choose (k + 1) :=
      succ_mul_choose_eq' N k
    have hle : N.choose k ≤ N.choose (k + 1) := choose_le_choose_succ _ _ (by omega)
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < k + 1)
    zify [hle]
    have h1' : ((k : ℤ) + 1) * N.choose (k + 1) = ((k : ℤ) + r + 2) * N.choose k := by
      exact_mod_cast h1
    have h2' : ((N : ℤ) + 1) * N.choose k = ((k : ℤ) + 1) * (N + 1).choose (k + 1) := by
      exact_mod_cast h2
    calc ((k : ℤ) + 1) * (((N : ℤ) + 1) * ((N.choose (k + 1) : ℤ) - N.choose k))
        = ((N : ℤ) + 1) * (((k : ℤ) + 1) * N.choose (k + 1) - ((k : ℤ) + 1) * N.choose k) := by
          ring
      _ = ((N : ℤ) + 1) * (((r : ℤ) + 1) * N.choose k) := by rw [h1']; ring
      _ = ((r : ℤ) + 1) * (((N : ℤ) + 1) * N.choose k) := by ring
      _ = ((k : ℤ) + 1) * (((r : ℤ) + 1) * (N + 1).choose (k + 1)) := by rw [h2']; ring

theorem mul_catalanConv (r m : ℕ) (hr : 1 ≤ r) :
    (2 * m + r) * catalanConv r m = r * (2 * m + r).choose m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [catalanConv_eq_ballotNum]
  exact mul_ballotNum r m

end Papers.arxiv_2611_15369
