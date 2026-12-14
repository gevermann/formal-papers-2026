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

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Analysis.SpecificLimits.Basic
public import Papers.arxiv_2611_15369.Orbits
import Mathlib.Data.List.Sort
import Mathlib.Data.Sym.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Counting order-preserving and decreasing order-preserving maps

Sections 2 and 3 of Higgins, *Combinatorial results for semigroups of order-preserving
mappings* (`main.tex:316–330`, `main.tex:590–760`).

`orderPres n` is `𝒪_n`, the order-preserving self-maps of `X_n` (here `Fin n`), and
`decOrderPres n` is `𝒞_n`, the order-preserving maps with `iα ≤ i` for all `i`.

## Main declarations

- `card_monotone_fin`: there are `C(r + n - 1, r)` order-preserving maps from an `r`-element
  chain to `X_n`; `result_1_2`: `|𝒪_n| = C(2n - 1, n - 1)`.
- `card_decOrderPres_succ`: the partition of `𝒞_{n+1}` by the last fixed point,
  `|𝒞_{n+1}| = ∑_{k ≤ n} |𝒞_k| |𝒞_{n-k}|` (the paper's proof of Result 1.4).
- `theorem_3_1`: **Theorem 3.1.** `|𝒞_n| = C_n`, the `n`th Catalan number.
- `card_indecomposable_decOrderPres`, `prop_3_2`: **Proposition 3.2.** `𝒞_n` has `C_{n-1}`
  indecomposable members, a proportion of `(n + 1) / (2(2n - 1))`.
- `sum_numOrbits_decOrderPres`, `prop_3_3`: **Proposition 3.3.** The total number of orbits
  over `𝒞_n` is `C_{n+1} - C_n`, so the mean number of orbits is `3n / (n + 2)`.
-/

public section

open Finset

namespace Papers.arxiv_2611_15369

/-- `𝒪_n`: the order-preserving maps `X_n → X_n`. -/
def orderPres (n : ℕ) : Finset (Fin n → Fin n) := {f | ∀ i j, i ≤ j → f i ≤ f j}

/-- `𝒞_n`: the decreasing order-preserving maps `X_n → X_n`. -/
def decOrderPres (n : ℕ) : Finset (Fin n → Fin n) :=
  {f | (∀ i j, i ≤ j → f i ≤ f j) ∧ ∀ i, f i ≤ i}

theorem mem_orderPres {n : ℕ} {f : Fin n → Fin n} : f ∈ orderPres n ↔ Monotone f := by
  simp [orderPres, Monotone]

theorem mem_decOrderPres {n : ℕ} {f : Fin n → Fin n} :
    f ∈ decOrderPres n ↔ Monotone f ∧ ∀ i, f i ≤ i := by
  simp [decOrderPres, Monotone]

/-! ### Order-preserving maps between chains -/

/-- The sorted multiset of values of a monotone map, as an element of `Sym (Fin n) r`. -/
def valueSym {r n : ℕ} (f : Fin r → Fin n) : Sym (Fin n) r :=
  ⟨(univ : Finset (Fin r)).val.map f, by simp⟩

/-- The monotone map listing a multiset in increasing order. -/
def symSort {r n : ℕ} (s : Sym (Fin n) r) : Fin r → Fin n := fun i ↦
  (Multiset.sort s.val).get ⟨i, by rw [Multiset.length_sort]; exact s.prop.symm ▸ i.isLt⟩

theorem symSort_monotone {r n : ℕ} (s : Sym (Fin n) r) : Monotone (symSort s) := by
  intro i j hij
  exact (Multiset.pairwise_sort s.val _).rel_get_of_le (Fin.mk_le_mk.mpr hij)

theorem ofFn_symSort {r n : ℕ} (s : Sym (Fin n) r) :
    List.ofFn (symSort s) = Multiset.sort s.val := by
  apply List.ext_get
  · simp
  · intro i h1 h2
    simp [symSort]

theorem symSort_valueSym {r n : ℕ} {f : Fin r → Fin n} (hf : Monotone f) :
    symSort (valueSym f) = f := by
  have hsort : Multiset.sort (valueSym f).val = List.ofFn f := by
    refine List.Perm.eq_of_sortedLE (Multiset.pairwise_sort _ _).sortedLE
      (List.sortedLE_ofFn_iff.mpr hf) ?_
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
    simp [valueSym]
  have h := ofFn_symSort (valueSym f)
  rw [hsort] at h
  exact List.ofFn_injective h

theorem valueSym_symSort {r n : ℕ} (s : Sym (Fin n) r) : valueSym (symSort s) = s := by
  apply Subtype.ext
  simp only [valueSym, Fin.univ_val_map, ofFn_symSort, Multiset.sort_eq]

theorem card_valueSym_filter {r n : ℕ} (f : Fin r → Fin n) (S : Finset (Fin n)) :
    ((valueSym f).1.filter (· ∈ S)).card = #{x : Fin r | f x ∈ S} := by
  rw [valueSym, Multiset.filter_map, Multiset.card_map]
  rfl

/-- **Section 2.** There are `C(r + n - 1, r)` order-preserving maps from an `r`-element chain
into `X_n`. -/
theorem card_monotone_fin (r n : ℕ) (hn : 1 ≤ n) :
    #({f : Fin r → Fin n | ∀ i j, i ≤ j → f i ≤ f j} : Finset _) = (r + n - 1).choose r := by
  rw [show r + n - 1 = Fintype.card (Fin n) + r - 1 by rw [Fintype.card_fin]; omega,
    ← Sym.card_sym_eq_choose, ← card_univ]
  refine card_nbij' valueSym symSort (fun _ _ ↦ mem_univ _) (fun s _ ↦ ?_) (fun f hf ↦ ?_)
    (fun s _ ↦ valueSym_symSort s)
  · simpa using fun i j h ↦ symSort_monotone s h
  · exact symSort_valueSym (by simpa [Monotone] using hf)

/-- **Result 1.2.** For `n ≥ 1`, `|𝒪_n| = C(2n - 1, n - 1)`. -/
theorem result_1_2 (n : ℕ) (hn : 1 ≤ n) : #(orderPres n) = (2 * n - 1).choose (n - 1) := by
  rw [orderPres, card_monotone_fin n n hn]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 1 + (m + 1) - 1 = 2 * (m + 1) - 1 by omega,
    show 2 * (m + 1) - 1 = (m + 1) + (m + 1 - 1) by omega, Nat.choose_symm_add]

/-! ### Decreasing order-preserving maps as sequences -/

/-- The sequence `(0α, 1α, …, (n-1)α)` of values of `α`. -/
def toSeq {n : ℕ} (f : Fin n → Fin n) : List ℕ := List.ofFn fun i ↦ (f i : ℕ)

/-- `l` is a weakly increasing sequence with `l[i] ≤ i` for all `i`. -/
structure IsDecSeq (l : List ℕ) : Prop where
  pairwise : l.Pairwise (· ≤ ·)
  le_index : ∀ i a : ℕ, l[i]? = some a → a ≤ i

/-- The sequences of the members of `𝒞_n`. -/
def decSeqs (n : ℕ) : Finset (List ℕ) := (decOrderPres n).image toSeq

theorem toSeq_injective {n : ℕ} : Function.Injective (toSeq (n := n)) := by
  intro f g h
  funext i
  exact Fin.ext (congrFun (List.ofFn_injective h) i)

theorem card_decSeqs (n : ℕ) : #(decSeqs n) = #(decOrderPres n) :=
  card_image_of_injective _ toSeq_injective

theorem mem_decSeqs {n : ℕ} {l : List ℕ} : l ∈ decSeqs n ↔ l.length = n ∧ IsDecSeq l := by
  constructor
  · rintro hl
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hl
    obtain ⟨hmono, hdec⟩ := mem_decOrderPres.mp hf
    refine ⟨by simp [toSeq], ?_, ?_⟩
    · exact (List.sortedLE_ofFn_iff.mpr fun i j h ↦ by simpa using hmono h).pairwise
    · intro i a ha
      simp only [toSeq, List.getElem?_ofFn] at ha
      split_ifs at ha with hi
      cases ha
      exact hdec ⟨i, hi⟩
  · rintro ⟨rfl, hsort, hdec⟩
    have hlt : ∀ i (h : i < l.length), l[i] < l.length := fun i h ↦
      lt_of_le_of_lt (hdec i _ (List.getElem?_eq_getElem h)) h
    refine mem_image.mpr ⟨fun i ↦ ⟨l[i], hlt i i.isLt⟩, mem_decOrderPres.mpr ⟨?_, ?_⟩, ?_⟩
    · intro i j hij
      exact Fin.mk_le_mk.mpr (hsort.rel_get_of_le hij)
    · intro i
      exact Fin.mk_le_mk.mpr (hdec i _ (List.getElem?_eq_getElem i.isLt))
    · simp [toSeq]

theorem toSeq_getElem? {n : ℕ} (f : Fin n → Fin n) (i : Fin n) :
    (toSeq f)[(i : ℕ)]? = some (f i : ℕ) := by
  simp [toSeq]

theorem IsDecSeq.lt_of_mem_take {l : List ℕ} (hl : IsDecSeq l) {k a : ℕ}
    (ha : a ∈ l.take k) : a < k := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have hik : i < k := by simp only [List.length_take] at hi; omega
  have hil : i < l.length := by simp only [List.length_take] at hi; omega
  have := hl.le_index i l[i] (List.getElem?_eq_getElem hil)
  simp only [List.getElem_take]
  omega

theorem IsDecSeq.le_of_mem_drop {l : List ℕ} (hl : IsDecSeq l) {k : ℕ} (hk : l[k]? = some k)
    {a : ℕ} (ha : a ∈ l.drop k) : k ≤ a := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  have hkl : k < l.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hk; cases hk
  have hj' : k + j < l.length := by simp only [List.length_drop] at hj; omega
  rw [List.getElem_drop]
  have hk' : l[k] = k := by rw [List.getElem?_eq_getElem hkl] at hk; exact Option.some_inj.mp hk
  calc k = l[k] := hk'.symm
    _ ≤ l[k + j] := hl.pairwise.rel_get_of_le (a := ⟨k, hkl⟩) (b := ⟨k + j, hj'⟩) (by simp)

/-- The right part `(lᵢ - k)_{i ≥ k}` of a sequence split at a fixed point `k`. -/
def rightPart (k : ℕ) (l : List ℕ) : List ℕ := (l.drop k).map (· - k)

/-- Gluing a left part and a right part at a new fixed point. -/
def glue (k : ℕ) (l r : List ℕ) : List ℕ := l ++ r.map (· + k)

theorem isDecSeq_take {l : List ℕ} (hl : IsDecSeq l) (k : ℕ) : IsDecSeq (l.take k) := by
  refine ⟨hl.pairwise.sublist (List.take_sublist _ _), fun i a ha ↦ hl.le_index i a ?_⟩
  rw [List.getElem?_take] at ha
  split_ifs at ha
  exact ha

theorem isDecSeq_rightPart {l : List ℕ} (hl : IsDecSeq l) (k : ℕ) :
    IsDecSeq (rightPart k l) := by
  refine ⟨(hl.pairwise.sublist (List.drop_sublist _ _)).map _ fun a b h ↦ Nat.sub_le_sub_right h k,
    fun j b hb ↦ ?_⟩
  simp only [rightPart, List.getElem?_map, List.getElem?_drop, Option.map_eq_some_iff] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  have := hl.le_index _ _ ha
  omega

theorem isDecSeq_glue {l r : List ℕ} (hl : IsDecSeq l) (hr : IsDecSeq r) {k : ℕ}
    (hlen : l.length = k) : IsDecSeq (glue k l r) := by
  refine ⟨?_, fun i a ha ↦ ?_⟩
  · rw [glue, List.pairwise_append]
    refine ⟨hl.pairwise, hr.pairwise.map _ fun a b h ↦ Nat.add_le_add_right h k, fun a ha b hb ↦ ?_⟩
    have ha' : a < k := hl.lt_of_mem_take (k := k) (by rwa [← hlen, List.take_length])
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hb
    omega
  · rw [glue, List.getElem?_append] at ha
    split_ifs at ha with hi
    · exact hl.le_index i a ha
    · rw [List.getElem?_map, Option.map_eq_some_iff] at ha
      obtain ⟨c, hc, rfl⟩ := ha
      have := hr.le_index _ _ hc
      omega

theorem glue_getElem?_self {l r : List ℕ} (hr : IsDecSeq r) (hr0 : r ≠ []) {k : ℕ}
    (hlen : l.length = k) : (glue k l r)[k]? = some k := by
  obtain ⟨b, t, rfl⟩ := List.exists_cons_of_ne_nil hr0
  have hb := hr.le_index 0 b (by simp)
  rw [glue, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  simp only [List.map_cons, List.getElem?_cons_zero, Option.some.injEq]
  omega

theorem take_glue {l r : List ℕ} {k : ℕ} (hlen : l.length = k) : (glue k l r).take k = l := by
  rw [glue, ← hlen, List.take_left']; rfl

theorem rightPart_glue {l r : List ℕ} {k : ℕ} (hlen : l.length = k) :
    rightPart k (glue k l r) = r := by
  rw [rightPart, glue, ← hlen, List.drop_left, List.map_map]
  conv_rhs => rw [← List.map_id r]
  exact List.map_congr_left fun a _ ↦ by simp

theorem glue_take_rightPart {l : List ℕ} (hl : IsDecSeq l) {k : ℕ} (hk : l[k]? = some k) :
    glue k (l.take k) (rightPart k l) = l := by
  have hkl : k ≤ l.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hk; cases hk
  rw [glue, rightPart, List.map_map]
  conv_rhs => rw [← List.take_append_drop k l]
  congr 1
  conv_rhs => rw [← List.map_id (l.drop k)]
  exact List.map_congr_left fun a ha ↦ by
    have := hl.le_of_mem_drop hk ha
    simp only [Function.comp_apply, id_eq]
    omega

theorem length_rightPart (k : ℕ) (l : List ℕ) : (rightPart k l).length = l.length - k := by
  simp [rightPart]

/-- **Splitting at a fixed point.** For `k < n` and any predicate `P`, the members of `𝒞_n`
fixing `k` whose right part satisfies `P` correspond to pairs of a member of `𝒞_k` and a member
of `𝒞_{n-k}` satisfying `P`. -/
theorem card_split (n k : ℕ) (hk : k < n) (P : List ℕ → Prop) [DecidablePred P] :
    #{l ∈ decSeqs n | l[k]? = some k ∧ P (rightPart k l)} =
      #(decSeqs k) * #{r ∈ decSeqs (n - k) | P r} := by
  rw [← card_product]
  refine card_nbij' (fun l ↦ (l.take k, rightPart k l)) (fun p ↦ glue k p.fst p.snd)
    (fun l hl ↦ ?_) (fun p hp ↦ ?_) (fun l hl ↦ ?_) (fun p hp ↦ ?_)
  · simp only [mem_coe, mem_filter, mem_decSeqs] at hl
    obtain ⟨⟨hlen, hdec⟩, -, hP⟩ := hl
    simp only [mem_coe, mem_product, mem_filter, mem_decSeqs]
    exact ⟨⟨by rw [List.length_take]; omega, isDecSeq_take hdec k⟩,
      ⟨by rw [length_rightPart]; omega, isDecSeq_rightPart hdec k⟩, hP⟩
  · simp only [mem_coe, mem_product, mem_filter, mem_decSeqs] at hp
    obtain ⟨⟨h1, d1⟩, ⟨h2, d2⟩, hP⟩ := hp
    simp only [mem_coe, mem_filter, mem_decSeqs]
    refine ⟨⟨by simp only [glue, List.length_append, List.length_map]; omega,
        isDecSeq_glue d1 d2 h1⟩,
      glue_getElem?_self d2 (by
        intro h; rw [h] at h2; simp only [List.length_nil] at h2; omega) h1, ?_⟩
    rwa [rightPart_glue h1]
  · simp only [mem_coe, mem_filter, mem_decSeqs] at hl
    obtain ⟨⟨-, hdec⟩, hk', -⟩ := hl
    exact glue_take_rightPart hdec hk'
  · simp only [mem_coe, mem_product, mem_filter, mem_decSeqs] at hp
    obtain ⟨⟨h1, -⟩, -, -⟩ := hp
    exact Prod.ext (take_glue h1) (rightPart_glue h1)

open scoped Classical in
/-- The sequences of indecomposable members of `𝒞_n`: no fixed point other than `0`. -/
noncomputable def indecSeqs (n : ℕ) : Finset (List ℕ) :=
  {r ∈ decSeqs n | ∀ j, 0 < j → r[j]? ≠ some j}

/-- Indecomposable members of `𝒞_{m+1}` correspond to members of `𝒞_m` (`r ↦ r.tail`). -/
theorem card_indecSeqs_succ (m : ℕ) : #(indecSeqs (m + 1)) = #(decSeqs m) := by
  refine card_nbij' List.tail (fun b ↦ 0 :: b) (fun r hr ↦ ?_) (fun b hb ↦ ?_)
    (fun r hr ↦ ?_) (fun b _ ↦ rfl)
  · simp only [mem_coe, indecSeqs, mem_filter, mem_decSeqs] at hr
    obtain ⟨⟨hlen, hs, hd⟩, hfix⟩ := hr
    simp only [mem_coe, mem_decSeqs]
    refine ⟨by simp [hlen], hs.sublist (List.tail_sublist _), fun i a ha ↦ ?_⟩
    have ha' : r[i + 1]? = some a := by rw [← ha, List.getElem?_tail]
    have h1 := hd _ _ ha'
    have h2 : a ≠ i + 1 := fun h ↦ hfix (i + 1) (by omega) (h ▸ ha')
    omega
  · simp only [mem_coe, mem_decSeqs] at hb
    obtain ⟨hlen, hs, hd⟩ := hb
    simp only [mem_coe, indecSeqs, mem_filter, mem_decSeqs]
    refine ⟨⟨by simp [hlen], List.pairwise_cons.mpr ⟨fun _ _ ↦ Nat.zero_le _, hs⟩,
      fun i a ha ↦ ?_⟩, fun j hj ha ↦ ?_⟩
    · rcases i with _ | i
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at ha; omega
      · simp only [List.getElem?_cons_succ] at ha
        have := hd i a ha
        omega
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      simp only [List.getElem?_cons_succ] at ha
      have := hd j _ ha
      omega
  · simp only [mem_coe, indecSeqs, mem_filter, mem_decSeqs] at hr
    obtain ⟨⟨hlen, -, hd⟩, -⟩ := hr
    obtain ⟨a, t, rfl⟩ : ∃ a t, r = a :: t :=
      List.exists_cons_of_ne_nil (by rintro rfl; simp at hlen)
    have := hd 0 a (by simp)
    simp only [List.tail_cons, List.cons.injEq, and_true]
    omega

theorem getElem?_zero_of_mem_decSeqs {n : ℕ} {l : List ℕ} (hl : l ∈ decSeqs (n + 1)) :
    l[0]? = some 0 := by
  obtain ⟨hlen, -, hd⟩ := mem_decSeqs.mp hl
  obtain ⟨a, t, rfl⟩ : ∃ a t, l = a :: t :=
    List.exists_cons_of_ne_nil (by rintro rfl; simp at hlen)
  have := hd 0 a (by simp)
  simp only [List.getElem?_cons_zero, Option.some.injEq]
  omega

/-- The last fixed point of a sequence. -/
def lastFix (l : List ℕ) : ℕ := ({k ∈ range l.length | l[k]? = some k} : Finset ℕ).sup id

theorem lastFix_spec {n : ℕ} {l : List ℕ} (hl : l ∈ decSeqs (n + 1)) {k : ℕ} :
    lastFix l = k ↔ l[k]? = some k ∧ ∀ j, k < j → l[j]? ≠ some j := by
  have hlen := (mem_decSeqs.mp hl).left
  set S : Finset ℕ := {k ∈ range l.length | l[k]? = some k}
  have hmemS : ∀ j, j ∈ S ↔ l[j]? = some j := by
    intro j
    simp only [S, mem_filter, mem_range, and_iff_right_iff_imp]
    intro h
    by_contra hj
    rw [List.getElem?_eq_none (by omega)] at h
    cases h
  have hne : S.Nonempty := ⟨0, (hmemS 0).mpr (getElem?_zero_of_mem_decSeqs hl)⟩
  obtain ⟨m, hmS, hm⟩ := exists_mem_eq_sup S hne id
  have hmax : ∀ j ∈ S, j ≤ m := fun j hj ↦ by
    have := le_sup (f := id) hj
    rw [hm] at this
    exact this
  have hlf : lastFix l = m := hm
  rw [hlf]
  constructor
  · rintro rfl
    exact ⟨(hmemS m).mp hmS, fun j hj h ↦ absurd (hmax j ((hmemS j).mpr h)) (by omega)⟩
  · rintro ⟨hk, hk'⟩
    have h1 := hmax k ((hmemS k).mpr hk)
    by_contra hne'
    exact hk' m (by omega) ((hmemS m).mp hmS)

theorem lastFix_lt {n : ℕ} {l : List ℕ} (hl : l ∈ decSeqs (n + 1)) : lastFix l < n + 1 := by
  have hlen := (mem_decSeqs.mp hl).left
  have h := (lastFix_spec hl).mp rfl
  by_contra hge
  rw [List.getElem?_eq_none (by omega)] at h
  exact absurd h.left (by simp)

/-- No fixed point after `k` in `l` iff no fixed point after `0` in the right part. -/
theorem noFix_iff_rightPart {l : List ℕ} (hl : IsDecSeq l) {k : ℕ} (hk : l[k]? = some k) :
    (∀ j, k < j → l[j]? ≠ some j) ↔ ∀ j, 0 < j → (rightPart k l)[j]? ≠ some j := by
  have hge : ∀ j a, l[k + j]? = some a → k ≤ a := fun j a ha ↦
    hl.le_of_mem_drop hk (by
      rw [List.mem_iff_getElem?]; exact ⟨j, by rw [List.getElem?_drop]; exact ha⟩)
  simp only [rightPart, List.getElem?_map, List.getElem?_drop]
  constructor
  · intro h j hj ha
    obtain ⟨a, ha, haj⟩ := Option.map_eq_some_iff.mp ha
    have := hge j a ha
    exact h (k + j) (by omega) (by rw [ha]; congr 1; omega)
  · intro h j hj ha
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hj
    refine h (j + 1) (by omega) ?_
    rw [show k + (j + 1) = k + j + 1 by omega, ha]
    simp only [Option.map_some, Option.some.injEq]
    omega

open scoped Classical in
/-- **Partition by the last fixed point** (the paper's proof of Result 1.4):
`|𝒞_{n+1}| = ∑_{k ≤ n} |𝒞_k| |𝒞_{n-k}|`. -/
theorem card_decOrderPres_succ (n : ℕ) :
    #(decOrderPres (n + 1)) =
      ∑ k ∈ range (n + 1), #(decOrderPres k) * #(decOrderPres (n - k)) := by
  rw [← card_decSeqs, card_eq_sum_card_fiberwise (f := lastFix) (t := range (n + 1))
    fun l hl ↦ mem_range.mpr (lastFix_lt hl)]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk : k < n + 1 := mem_range.mp hk
  have hfib : {l ∈ decSeqs (n + 1) | lastFix l = k} =
      {l ∈ decSeqs (n + 1) | l[k]? = some k ∧
        (fun r ↦ ∀ j, 0 < j → r[j]? ≠ some j) (rightPart k l)} := by
    refine filter_congr fun l hl ↦ ?_
    rw [lastFix_spec hl]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (noFix_iff_rightPart (mem_decSeqs.mp hl).right h1).mp h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (noFix_iff_rightPart (mem_decSeqs.mp hl).right h1).mpr h2⟩
  rw [hfib]
  refine (card_split (n + 1) k hk (fun r ↦ ∀ j, 0 < j → r[j]? ≠ some j)).trans ?_
  rw [card_decSeqs, show n + 1 - k = (n - k) + 1 by omega, ← card_decSeqs (n - k),
    ← card_indecSeqs_succ]
  rfl

/-- **Theorem 3.1.** `|𝒞_n| = C_n`, the `n`th Catalan number. -/
theorem theorem_3_1 (n : ℕ) : #(decOrderPres n) = catalan n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [catalan_zero, ← card_decSeqs]
      rw [card_eq_one]
      refine ⟨[], ?_⟩
      ext l
      simp only [mem_decSeqs, mem_singleton, List.length_eq_zero_iff]
      constructor
      · exact fun h ↦ h.left
      · rintro rfl; exact ⟨rfl, List.Pairwise.nil, fun i a h ↦ by simp at h⟩
    · rw [card_decOrderPres_succ, catalan_succ, ← Fin.sum_univ_eq_sum_range
        (fun k ↦ #(decOrderPres k) * #(decOrderPres (n - k)))]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [ih k (by omega), ih (n - k) (by omega)]

/-! ### Fixed points and orbits of members of `𝒞_n` -/

theorem card_fix_eq {n : ℕ} (f : Fin n → Fin n) :
    #({i | f i = i} : Finset (Fin n)) = #{k ∈ range n | (toSeq f)[k]? = some k} := by
  refine card_bij (fun i _ ↦ (i : ℕ)) (fun i hi ↦ ?_) (fun i _ j _ h ↦ Fin.ext h) (fun k hk ↦ ?_)
  · simp only [mem_filter, mem_univ, true_and] at hi
    simp only [mem_filter, mem_range, i.isLt, true_and, toSeq_getElem?, hi]
  · simp only [mem_filter, mem_range] at hk
    obtain ⟨hkn, hk⟩ := hk
    rw [toSeq_getElem? f ⟨k, hkn⟩] at hk
    refine ⟨⟨k, hkn⟩, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    exact Fin.ext (Option.some_inj.mp hk)

theorem numOrbits_eq_card_fix {n : ℕ} {f : Fin n → Fin n} (hf : Monotone f) :
    numOrbits f = #({i | f i = i} : Finset (Fin n)) := by
  rw [numOrbits_eq_card_fixedPoints hf, Fintype.card_subtype]

open scoped Classical in
/-- **Proposition 3.2 (count).** For `n ≥ 1`, `𝒞_n` has exactly `C_{n-1}` indecomposable
members, i.e. members with a single orbit. -/
theorem card_indecomposable_decOrderPres (n : ℕ) :
    #{f ∈ decOrderPres (n + 1) | numOrbits f = 1} = catalan n := by
  rw [← theorem_3_1, ← card_decSeqs, ← card_indecSeqs_succ, indecSeqs, decSeqs, filter_image,
    card_image_of_injective _ toSeq_injective]
  congr 1
  refine filter_congr fun f hf ↦ ?_
  have hmono := (mem_decOrderPres.mp hf).left
  have h0 : (toSeq f)[0]? = some 0 :=
    getElem?_zero_of_mem_decSeqs (mem_image_of_mem toSeq hf)
  rw [numOrbits_eq_card_fix hmono, card_fix_eq]
  have h0mem : 0 ∈ ({k ∈ range (n + 1) | (toSeq f)[k]? = some k} : Finset ℕ) := by
    simp [h0]
  constructor
  · intro h j hj hfix
    have hjmem : j ∈ ({k ∈ range (n + 1) | (toSeq f)[k]? = some k} : Finset ℕ) := by
      simp only [mem_filter, mem_range, hfix, and_true]
      by_contra hjn
      rw [List.getElem?_eq_none (by rw [toSeq, List.length_ofFn]; omega)] at hfix
      cases hfix
    obtain ⟨a, ha⟩ := card_eq_one.mp h
    have := (ha ▸ hjmem : j ∈ ({a} : Finset ℕ))
    have := (ha ▸ h0mem : 0 ∈ ({a} : Finset ℕ))
    simp_all
  · intro h
    rw [card_eq_one]
    refine ⟨0, eq_singleton_iff_unique_mem.mpr ⟨h0mem, fun j hj ↦ ?_⟩⟩
    simp only [mem_filter] at hj
    by_contra hj0
    exact h j (Nat.pos_of_ne_zero hj0) hj.right

theorem succ_mul_catalan_succ (n : ℕ) :
    (n + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n := by
  have h1 := succ_mul_catalan_eq_centralBinom (n + 1)
  have h2 := succ_mul_catalan_eq_centralBinom n
  have h3 := Nat.succ_mul_centralBinom_succ n
  have hpos : 0 < n + 1 := Nat.succ_pos n
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc (n + 1) * ((n + 2) * catalan (n + 1)) = (n + 1) * Nat.centralBinom (n + 1) := by
        rw [← h1]
    _ = 2 * (2 * n + 1) * Nat.centralBinom n := h3
    _ = (n + 1) * (2 * (2 * n + 1) * catalan n) := by rw [← h2]; ring

theorem catalan_pos (n : ℕ) : 0 < catalan n := by
  have h := succ_mul_catalan_eq_centralBinom n
  have := Nat.centralBinom_pos n
  rcases Nat.eq_zero_or_pos (catalan n) with h0 | h0
  · rw [h0, mul_zero] at h; omega
  · exact h0

/-- **Proposition 3.2.** For `n ≥ 1`, the proportion of indecomposable members of `𝒞_n` is
`C_{n-1} / C_n = (n + 1) / (2(2n - 1))`. -/
theorem prop_3_2 (n : ℕ) (hn : 1 ≤ n) :
    (#{f ∈ decOrderPres n | numOrbits f = 1} : ℚ) / #(decOrderPres n) =
      (n + 1) / (2 * (2 * n - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [card_indecomposable_decOrderPres, theorem_3_1]
  have h := succ_mul_catalan_succ m
  have hc : (0 : ℚ) < catalan m := by exact_mod_cast catalan_pos m
  have hc' : (0 : ℚ) < catalan (m + 1) := by exact_mod_cast catalan_pos (m + 1)
  have hq : ((m : ℚ) + 2) * catalan (m + 1) = 2 * (2 * m + 1) * catalan m := by
    exact_mod_cast h
  push_cast
  have hm : (0 : ℚ) ≤ m := m.cast_nonneg
  rw [div_eq_div_iff hc'.ne' (ne_of_gt (by linarith))]
  linear_combination (-1 : ℚ) * hq

/-- **Proposition 3.2 (monotonicity).** For `1 ≤ m < n`, the proportion of indecomposable members
of `𝒞_n` is strictly less than that of `𝒞_m`. -/
theorem prop_3_2_strictAnti {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    (#{f ∈ decOrderPres n | numOrbits f = 1} : ℚ) / #(decOrderPres n) <
      (#{f ∈ decOrderPres m | numOrbits f = 1} : ℚ) / #(decOrderPres m) := by
  rw [prop_3_2 n (hm.trans hmn.le), prop_3_2 m hm]
  have hm' : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have hmn' : (m : ℚ) < n := by exact_mod_cast hmn
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- **Proposition 3.2 (limit).** The proportion of indecomposable members of `𝒞_n` tends to
`1 / 4` as `n → ∞`. -/
theorem prop_3_2_tendsto :
    Filter.Tendsto
      (fun n : ℕ ↦ ((#{f ∈ decOrderPres n | numOrbits f = 1} : ℚ) / #(decOrderPres n) : ℝ))
      Filter.atTop (nhds (1 / 4 : ℝ)) := by
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      ((#{f ∈ decOrderPres n | numOrbits f = 1} : ℝ) / #(decOrderPres n)) =
        (1 + 1 / (n : ℝ)) / (4 - 2 / (n : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hq := congrArg (Rat.cast (K := ℝ)) (prop_3_2 n hn)
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have h2n : 2 * (n : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h4n : (4 : ℝ) - 2 / (n : ℝ) ≠ 0 := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have : (2 : ℝ) / n ≤ 2 := div_le_self (by norm_num) hn1
      linarith
    calc ((#{f ∈ decOrderPres n | numOrbits f = 1} : ℝ) / #(decOrderPres n))
        = ((n : ℝ) + 1) / (2 * (2 * (n : ℝ) - 1)) := by simpa using hq
      _ = (1 + 1 / (n : ℝ)) / (4 - 2 / (n : ℝ)) := by
          rw [div_eq_div_iff (by positivity) h4n]
          field_simp
          ring
  simp only [Rat.cast_natCast]
  rw [Filter.tendsto_congr' hev]
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 + 1 / (n : ℝ)) Filter.atTop (nhds (1 + 0)) := by
    simpa only [one_div] using tendsto_const_nhds.add hinv
  have h2 : Filter.Tendsto (fun n : ℕ ↦ 4 - 2 / (n : ℝ)) Filter.atTop (nhds (4 - 2 * 0)) := by
    simpa only [div_eq_mul_inv] using tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)
  convert Filter.Tendsto.div h1 h2 (by norm_num) using 1
  norm_num

/-- **Proposition 3.3 (total).** The total number of orbits over `𝒞_n` is `C_{n+1} - C_n`. -/
theorem sum_numOrbits_decOrderPres (n : ℕ) :
    ∑ f ∈ decOrderPres n, numOrbits f = catalan (n + 1) - catalan n := by
  have hsum : ∑ f ∈ decOrderPres n, numOrbits f =
      ∑ l ∈ decSeqs n, #{k ∈ range n | l[k]? = some k} := by
    rw [decSeqs, sum_image fun f _ g _ h ↦ toSeq_injective h]
    refine sum_congr rfl fun f hf ↦ ?_
    rw [numOrbits_eq_card_fix (mem_decOrderPres.mp hf).left, card_fix_eq]
  rw [hsum]
  simp only [card_filter]
  rw [sum_comm]
  have hk : ∀ k ∈ range n, ∑ l ∈ decSeqs n, (if l[k]? = some k then 1 else 0) =
      catalan k * catalan (n - k) := by
    intro k hk
    rw [← card_filter]
    have := card_split n k (mem_range.mp hk) (fun _ ↦ True)
    simp only [and_true, filter_true] at this
    rw [this, card_decSeqs, card_decSeqs, theorem_3_1, theorem_3_1]
  rw [sum_congr rfl hk, catalan_succ, Fin.sum_univ_eq_sum_range
    (fun k ↦ catalan k * catalan (n - k)) (n + 1), sum_range_succ, Nat.sub_self, catalan_zero,
    mul_one, Nat.add_sub_cancel]

/-- **Proposition 3.3.** The mean number of orbits of a random member of `𝒞_n` is
`3n / (n + 2)`. -/
theorem prop_3_3 (n : ℕ) :
    (∑ f ∈ decOrderPres n, (numOrbits f : ℚ)) / #(decOrderPres n) = 3 * n / (n + 2) := by
  rw [← Nat.cast_sum, sum_numOrbits_decOrderPres, theorem_3_1]
  have h := succ_mul_catalan_succ n
  have hle : catalan n ≤ catalan (n + 1) := by
    have : (n + 2) * catalan n ≤ (n + 2) * catalan (n + 1) := by
      rw [h]; exact Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hc : (0 : ℚ) < catalan n := by exact_mod_cast catalan_pos n
  have hq : ((n : ℚ) + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n := by
    exact_mod_cast h
  rw [Nat.cast_sub hle, div_eq_div_iff hc.ne' (by positivity)]
  linear_combination hq

end Papers.arxiv_2611_15369
