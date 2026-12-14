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

public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Papers.arxiv_2611_15369.Counting
public import Papers.arxiv_2611_15369.Preliminaries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Section 2: Rank and orbit statistics on `𝒪_n`

Section 2 of Higgins, *Combinatorial results for semigroups of order-preserving mappings*:

- `rank`, `card_orderPres_rank`, `lemma_2_1_mean`, `lemma_2_1_variance`, `lemma_2_1_stdDev`:
  **Lemma 2.1.** The mean rank on `𝒪_n` is `n² / (2n - 1)`, variance is
  `n²(n - 1) / (2(2n - 1)²)`, and standard deviation is `n √(n - 1) / (√2 (2n - 1))`.
- `card_subDiag`, `card_superDiag`: Catalan counts for subdiagonal and superdiagonal maps.
-/

public section

open Finset

namespace Papers.arxiv_2611_15369

/-! ### Lemma 2.1: Mean and standard deviation of rank on `𝒪_n` -/

/-- The rank (image cardinality) of a self-map of `Fin n`. -/
def rank {n : ℕ} (f : Fin n → Fin n) : ℕ := #(univ.image f)

@[simp]
theorem rank_eq_card_image {n : ℕ} (f : Fin n → Fin n) : rank f = #(univ.image f) := by rfl

theorem rank_pos {n : ℕ} (hn : 1 ≤ n) (f : Fin n → Fin n) : 1 ≤ rank f := by
  have : (univ.image f).Nonempty := ⟨f ⟨0, hn⟩, mem_image_of_mem f (mem_univ _)⟩
  exact Finset.card_pos.mpr this

theorem rank_le {n : ℕ} (f : Fin n → Fin n) : rank f ≤ n := by
  calc rank f ≤ #(univ : Finset (Fin n)) := card_image_le
    _ = n := by rw [card_univ, Fintype.card_fin]

private def toRankPair {n : ℕ} (f : Fin n → Fin n) : Finset (Fin n) × Finset (Fin (n - 1)) :=
  (univ.image f, univ.filter fun j : Fin (n - 1) ↦
    f ⟨j.1, by omega⟩ < f ⟨j.1 + 1, by omega⟩)

private def ofRankPair {n : ℕ} (hn : 1 ≤ n)
    (p : Finset (Fin n) × Finset (Fin (n - 1))) (i : Fin n) : Fin n :=
  let s := p.1.sort (· ≤ ·)
  let idx := #{j ∈ p.2 | j.1 < i.1}
  if h : idx < s.length then s[idx] else ⟨0, hn⟩

private theorem ofRankPair_idx_lt {n k : ℕ} {p : Finset (Fin n) × Finset (Fin (n - 1))}
    (hp1 : #p.1 = k) (hp2 : #p.2 = k - 1) (hk : 1 ≤ k) (i : Fin n) :
    #{j ∈ p.2 | j.1 < i.1} < (p.1.sort (· ≤ ·)).length := by
  rw [length_sort, hp1]
  calc #{j ∈ p.2 | j.1 < i.1} ≤ #p.2 := card_le_card (filter_subset _ _)
    _ = k - 1 := hp2
    _ < k := by omega

private theorem ofRankPair_eq {n : ℕ} (hn : 1 ≤ n)
    (p : Finset (Fin n) × Finset (Fin (n - 1))) (i : Fin n)
    (h : #{j ∈ p.2 | j.1 < i.1} < (p.1.sort (· ≤ ·)).length) :
    ofRankPair hn p i = (p.1.sort (· ≤ ·))[#{j ∈ p.2 | j.1 < i.1}] := by
  unfold ofRankPair; simp only [h, ↓reduceDIte]

private theorem ofRankPair_monotone {n k : ℕ} (hn : 1 ≤ n)
    {p : Finset (Fin n) × Finset (Fin (n - 1))}
    (hp1 : #p.1 = k) (hp2 : #p.2 = k - 1) (hk : 1 ≤ k) :
    Monotone (ofRankPair hn p) := by
  intro i1 i2 hi
  have h1 := ofRankPair_idx_lt hp1 hp2 hk i1
  have h2 := ofRankPair_idx_lt hp1 hp2 hk i2
  have hle : #{j ∈ p.2 | j.1 < i1.1} ≤ #{j ∈ p.2 | j.1 < i2.1} := by
    refine card_le_card fun j hj ↦ ?_
    simp only [mem_filter] at hj ⊢
    exact ⟨hj.1, lt_of_lt_of_le hj.2 hi⟩
  rw [ofRankPair_eq hn p i1 h1, ofRankPair_eq hn p i2 h2]
  exact (pairwise_sort p.1 (· ≤ ·)).rel_get_of_le (Fin.mk_le_mk.mpr hle)

private theorem count_lt_sort_elem {α : Type*} [LinearOrder α] (s : Finset α) {m : ℕ}
    (hm : m < (s.sort (· ≤ ·)).length) :
    #{j ∈ s | j < (s.sort (· ≤ ·))[m]} = m := by
  have hnodup := sort_nodup s (· ≤ ·)
  have hsorted := pairwise_sort s (· ≤ ·)
  have hsub : {j ∈ s | j < (s.sort (· ≤ ·))[m]} = ((s.sort (· ≤ ·)).take m).toFinset := by
    ext j
    simp only [mem_filter, List.mem_toFinset]
    constructor
    · intro ⟨hj, hj_lt⟩
      rw [← mem_sort (· ≤ ·)] at hj
      obtain ⟨t, ht_lt, rfl⟩ := List.getElem_of_mem hj
      have ht_m : t < m := by
        by_contra hge
        have hle : (s.sort (· ≤ ·))[m] ≤ (s.sort (· ≤ ·))[t] :=
          hsorted.rel_get_of_le (Fin.mk_le_mk.mpr (not_lt.mp hge))
        exact absurd (lt_of_le_of_lt hle hj_lt) (lt_irrefl _)
      rw [List.mem_iff_getElem]
      exact ⟨t, by rw [List.length_take, min_eq_left hm.le]; exact ht_m, by simp⟩
    · intro hj
      obtain ⟨t, ht_lt, rfl⟩ := List.getElem_of_mem hj
      simp only [List.length_take, lt_min_iff] at ht_lt
      rw [List.getElem_take]
      refine ⟨(mem_sort (· ≤ ·)).mp (List.getElem_mem _), ?_⟩
      refine lt_of_le_of_ne (hsorted.rel_get_of_le (Fin.mk_le_mk.mpr ht_lt.1.le)) ?_
      intro heq
      have := hnodup.getElem_inj_iff.mp heq
      have ht_m : t < m := ht_lt.1
      omega
  rw [hsub, List.toFinset_card_of_nodup (hnodup.sublist (List.take_sublist _ _)),
    List.length_take, min_eq_left hm.le]

private theorem image_ofRankPair {n k : ℕ} (hn : 1 ≤ n)
    {p : Finset (Fin n) × Finset (Fin (n - 1))}
    (hp1 : #p.1 = k) (hp2 : #p.2 = k - 1) (hk : 1 ≤ k) :
    univ.image (ofRankPair hn p) = p.1 := by
  ext y
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    have hi := ofRankPair_idx_lt hp1 hp2 hk i
    rw [ofRankPair_eq hn p i hi]
    exact (mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  · intro hy
    rw [← mem_sort (· ≤ ·)] at hy
    obtain ⟨m, hm_lt, rfl⟩ := List.getElem_of_mem hy
    have hm_k : m < k := by rw [length_sort, hp1] at hm_lt; exact hm_lt
    let s2 := p.2.sort (· ≤ ·)
    have hs2_len : s2.length = k - 1 := by rw [length_sort, hp2]
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · refine ⟨⟨0, hn⟩, ?_⟩
      have h0 : #{j ∈ p.2 | j.1 < 0} = 0 := by simp
      have h0' : #{j ∈ p.2 | j.1 < (⟨0, hn⟩ : Fin n).1} < (p.1.sort (· ≤ ·)).length := by
        simpa [h0] using hm_lt
      rw [ofRankPair_eq hn p ⟨0, hn⟩ h0']
      simp
    · have hm1 : m - 1 < s2.length := by omega
      let j₀ := s2[m - 1]
      have hcnt : #{j ∈ p.2 | j.1 < j₀.1 + 1} = m := by
        have hiff : ∀ j ∈ p.2, j.1 < j₀.1 + 1 ↔ j < j₀ ∨ j = j₀ := fun j _ ↦ by
          rw [Fin.lt_def, Fin.ext_iff]
          omega
        have hsub : {j ∈ p.2 | j.1 < j₀.1 + 1} = insert j₀ {j ∈ p.2 | j < j₀} := by
          ext j
          simp only [mem_filter, mem_insert]
          constructor
          · intro ⟨hj, hj_lt⟩
            rcases (hiff j hj).mp hj_lt with hlt | rfl
            · exact Or.inr ⟨hj, hlt⟩
            · exact Or.inl rfl
          · rintro (rfl | ⟨hj, hlt⟩)
            · exact ⟨(mem_sort (· ≤ ·)).mp (List.getElem_mem hm1), by omega⟩
            · exact ⟨hj, (hiff j hj).mpr (Or.inl hlt)⟩
        have hnot : j₀ ∉ {j ∈ p.2 | j < j₀} := by simp
        rw [hsub, card_insert_of_notMem hnot, count_lt_sort_elem p.2 hm1]
        omega
      refine ⟨⟨j₀.1 + 1, by omega⟩, ?_⟩
      have hlt' := ofRankPair_idx_lt hp1 hp2 hk ⟨j₀.1 + 1, by omega⟩
      rw [ofRankPair_eq hn p ⟨j₀.1 + 1, by omega⟩ hlt']
      simp only [hcnt]

theorem card_orderPres_rank (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (_hkn : k ≤ n) :
    #{f ∈ orderPres n | rank f = k} = n.choose k * (n - 1).choose (k - 1) := by
  classical
  have hL : #(powersetCard k (univ : Finset (Fin n))) *
      #(powersetCard (k - 1) (univ : Finset (Fin (n - 1)))) =
      n.choose k * (n - 1).choose (k - 1) := by
    rw [card_powersetCard, card_powersetCard, card_univ, card_univ, Fintype.card_fin,
      Fintype.card_fin]
  rw [← hL, ← card_product]
  refine card_nbij' toRankPair (ofRankPair hn) (fun f hf ↦ ?_) (fun p hp ↦ ?_)
    (fun f hf ↦ ?_) (fun p hp ↦ ?_)
  · simp only [mem_coe, mem_filter, mem_orderPres] at hf
    obtain ⟨hf_mono, hrank⟩ := hf
    simp only [mem_coe, mem_product, mem_powersetCard, subset_univ, true_and, toRankPair]
    refine ⟨hrank, ?_⟩
    have hjump_eq : #{j : Fin (n - 1) | f ⟨j.1, by omega⟩ < f ⟨j.1 + 1, by omega⟩} + 1 =
        #(univ.image f) := by
      have himg : univ.image f = insert (f ⟨0, hn⟩)
          ((univ.filter fun j : Fin (n - 1) ↦
            f ⟨j.1, by omega⟩ < f ⟨j.1 + 1, by omega⟩).image fun j ↦ f ⟨j.1 + 1, by omega⟩) := by
        ext y
        simp only [mem_image, mem_univ, true_and, mem_insert, mem_filter]
        constructor
        · rintro ⟨x, rfl⟩
          have hex : ∃ m : ℕ, ∃ hm : m < n, f ⟨m, hm⟩ = f x := ⟨x.1, x.isLt, rfl⟩
          let m := Nat.find hex
          obtain ⟨hm_lt, hm_eq⟩ := Nat.find_spec hex
          rcases Nat.eq_zero_or_pos m with h0 | hpos
          · left
            have h0' : (⟨m, hm_lt⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext h0
            rw [← hm_eq, h0']
          · right
            have hlt : f ⟨m - 1, by omega⟩ < f ⟨m, hm_lt⟩ := by
              refine lt_of_le_of_ne (hf_mono (Fin.mk_le_mk.mpr (by omega))) ?_
              intro heq
              exact Nat.find_min hex (by omega : m - 1 < m) ⟨by omega, heq.trans hm_eq⟩
            have hcongr : (⟨m - 1 + 1, by omega⟩ : Fin n) = ⟨m, hm_lt⟩ := by
              ext; dsimp only; omega
            refine ⟨⟨m - 1, by omega⟩, ?_, ?_⟩
            · rw [hcongr]; exact hlt
            · rw [← hm_eq, hcongr]
        · rintro (rfl | ⟨j, _, rfl⟩)
          · exact ⟨⟨0, hn⟩, rfl⟩
          · exact ⟨⟨j.1 + 1, by omega⟩, rfl⟩
      have hnot : f ⟨0, hn⟩ ∉ (univ.filter fun j : Fin (n - 1) ↦
          f ⟨j.1, by omega⟩ < f ⟨j.1 + 1, by omega⟩).image fun j ↦ f ⟨j.1 + 1, by omega⟩ := by
        simp only [mem_image, mem_filter, mem_univ, true_and]
        rintro ⟨j, hj, heq⟩
        have hle : f ⟨0, hn⟩ ≤ f ⟨j.1, by omega⟩ :=
          hf_mono (Fin.mk_le_mk.mpr (Nat.zero_le _))
        rw [← heq] at hle
        exact absurd hj (not_lt.mpr hle)
      have hinj : Set.InjOn (fun j : Fin (n - 1) ↦ f ⟨j.1 + 1, by omega⟩)
          (univ.filter fun j : Fin (n - 1) ↦ f ⟨j.1, by omega⟩ < f ⟨j.1 + 1, by omega⟩) := by
        intro j1 hj1 j2 hj2 heq
        simp only [mem_coe, mem_filter, mem_univ, true_and] at hj1 hj2
        by_contra hne
        dsimp only at heq
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
        · have hle : f ⟨j1.1 + 1, by omega⟩ ≤ f ⟨j2.1, by omega⟩ :=
            hf_mono (Fin.mk_le_mk.mpr (by omega))
          rw [heq] at hle
          exact absurd hj2 (not_lt.mpr hle)
        · have hle : f ⟨j2.1 + 1, by omega⟩ ≤ f ⟨j1.1, by omega⟩ :=
            hf_mono (Fin.mk_le_mk.mpr (by omega))
          rw [← heq] at hle
          exact absurd hj1 (not_lt.mpr hle)
      rw [himg, card_insert_of_notMem hnot, card_image_of_injOn hinj]
    dsimp only [rank] at hrank
    omega
  · simp only [mem_coe, mem_product, mem_powersetCard, subset_univ, true_and] at hp
    simp only [mem_coe, mem_filter, mem_orderPres]
    refine ⟨ofRankPair_monotone hn hp.1 hp.2 hk, ?_⟩
    rw [rank, image_ofRankPair hn hp.1 hp.2 hk, hp.1]
  · simp only [mem_coe, mem_filter, mem_orderPres] at hf
    obtain ⟨hf_mono, hrank⟩ := hf
    ext i
    have hmem : f i ∈ (univ.image f).sort (· ≤ ·) :=
      (mem_sort (· ≤ ·)).mpr (mem_image_of_mem f (mem_univ i))
    obtain ⟨m, hm_lt, hm_eq⟩ := List.getElem_of_mem hmem
    have hm_cnt : #{y ∈ univ.image f | y < f i} = m := by
      rw [← hm_eq]; exact count_lt_sort_elem (univ.image f) hm_lt
    have hlt_eq : #{j : Fin (n - 1) | f ⟨j.1, by omega⟩ < f ⟨j.1 + 1, by omega⟩ ∧ j.1 < i.1} =
        #{y ∈ univ.image f | y < f i} := by
      have himg_lt : {y ∈ univ.image f | y < f i} =
          (univ.filter fun j : Fin (n - 1) ↦
            f ⟨j.1, by omega⟩ < f ⟨j.1 + 1, by omega⟩ ∧ j.1 < i.1).image
            fun j ↦ f ⟨j.1, by omega⟩ := by
        ext y
        simp only [mem_filter, mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨⟨x, rfl⟩, hlt⟩
          have hx_lt : x < i := by
            by_contra hge
            exact absurd hlt (not_lt.mpr (hf_mono (not_lt.mp hge)))
          let S := (range i.1).filter fun m ↦ ∃ hm : m < n, f ⟨m, hm⟩ = f x
          have hne : S.Nonempty := ⟨x.1, mem_filter.mpr ⟨mem_range.mpr hx_lt, x.isLt, rfl⟩⟩
          let m₀ := S.max' hne
          obtain ⟨hm₀_lt, hm₀_eq⟩ := mem_filter.mp (max'_mem S hne)
          rw [mem_range] at hm₀_lt
          obtain ⟨hm₀_n, hm₀_fx⟩ := hm₀_eq
          refine ⟨⟨m₀, by omega⟩, ⟨?_, hm₀_lt⟩, hm₀_fx⟩
          by_cases hm1 : m₀ + 1 < i.1
          · refine lt_of_le_of_ne (hf_mono (Fin.mk_le_mk.mpr (by omega))) fun heq ↦ ?_
            have hmem' : m₀ + 1 ∈ S := mem_filter.mpr ⟨mem_range.mpr hm1, by omega,
              heq.symm.trans hm₀_fx⟩
            exact absurd (le_max' S (m₀ + 1) hmem') (by omega)
          · have hm₀_i : m₀ + 1 = i.1 := Nat.le_antisymm hm₀_lt (not_lt.mp hm1)
            have heqi : (⟨m₀ + 1, hm₀_i ▸ i.isLt⟩ : Fin n) = i := Fin.ext hm₀_i
            rw [heqi, hm₀_fx]; exact hlt
        · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
          exact ⟨⟨⟨j.1, by omega⟩, rfl⟩,
            lt_of_lt_of_le hj1 (hf_mono (Fin.mk_le_mk.mpr (by omega)))⟩
      rw [himg_lt, card_image_of_injOn]
      intro j1 hj1 j2 hj2 heq
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hj1 hj2
      by_contra hne
      dsimp only at heq
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have hle : f ⟨j1.1 + 1, by omega⟩ ≤ f ⟨j2.1, by omega⟩ :=
          hf_mono (Fin.mk_le_mk.mpr (by omega))
        rw [← heq] at hle
        exact absurd hj1.1 (not_lt.mpr hle)
      · have hle : f ⟨j2.1 + 1, by omega⟩ ≤ f ⟨j1.1, by omega⟩ :=
          hf_mono (Fin.mk_le_mk.mpr (by omega))
        rw [heq] at hle
        exact absurd hj2.1 (not_lt.mpr hle)
    have hidx : #{j ∈ (toRankPair f).2 | j.1 < i.1} = m := by
      simp only [toRankPair, filter_filter]
      rw [show #{j : Fin (n - 1) | f ⟨j.1, by omega⟩ < f ⟨j.1 + 1, by omega⟩ ∧ j.1 < i.1} =
        m from hlt_eq.trans hm_cnt]
    have hidx_lt : #{j ∈ (toRankPair f).2 | j.1 < i.1} <
        ((toRankPair f).1.sort (· ≤ ·)).length := by
      rw [hidx]; exact hm_lt
    rw [ofRankPair_eq hn (toRankPair f) i hidx_lt]
    simp_rw [hidx]
    dsimp only [toRankPair]
    exact congr_arg Fin.val hm_eq
  · simp only [mem_coe, mem_product, mem_powersetCard, subset_univ, true_and] at hp
    obtain ⟨hp1, hp2⟩ := hp
    ext1
    · exact image_ofRankPair hn hp1 hp2 hk
    · have hnodup := sort_nodup p.1 (· ≤ ·)
      have hsorted := pairwise_sort p.1 (· ≤ ·)
      ext j
      simp only [toRankPair, mem_filter, mem_univ, true_and]
      have h1 := ofRankPair_idx_lt hp1 hp2 hk ⟨j.1, by omega⟩
      have h2 := ofRankPair_idx_lt hp1 hp2 hk ⟨j.1 + 1, by omega⟩
      dsimp only at h1 h2 ⊢
      rw [ofRankPair_eq hn p ⟨j.1, by omega⟩ h1, ofRankPair_eq hn p ⟨j.1 + 1, by omega⟩ h2]
      dsimp only
      have hdiff : {a ∈ p.2 | a.1 < j.1 + 1} =
          if j ∈ p.2 then insert j {a ∈ p.2 | a.1 < j.1} else {a ∈ p.2 | a.1 < j.1} := by
        ext a
        split_ifs with hj
        · simp only [mem_filter, mem_insert]; constructor
          · rintro ⟨ha, ha_lt⟩; rcases eq_or_lt_of_le (by omega : a.1 ≤ j.1) with h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr ⟨ha, h⟩
          · rintro (rfl | ⟨ha, ha_lt⟩)
            · exact ⟨hj, by omega⟩
            · exact ⟨ha, by omega⟩
        · simp only [mem_filter]; constructor
          · rintro ⟨ha, ha_lt⟩
            exact ⟨ha, lt_of_le_of_ne (by omega) fun h ↦ hj (Fin.ext h ▸ ha)⟩
          · rintro ⟨ha, ha_lt⟩; exact ⟨ha, by omega⟩
      constructor
      · intro hlt
        by_contra hj
        have hcard : #({a ∈ p.2 | a.1 < j.1 + 1}) = #({a ∈ p.2 | a.1 < j.1}) := by
          rw [hdiff, ite_eq_right (fun h ↦ absurd h hj)]
        have heq : (p.1.sort (· ≤ ·))[#({a ∈ p.2 | a.1 < j.1})] =
            (p.1.sort (· ≤ ·))[#({a ∈ p.2 | a.1 < j.1 + 1})] := by
          congr 1; exact hcard.symm
        exact absurd heq (ne_of_lt hlt)
      · intro hj
        have hcard : #({a ∈ p.2 | a.1 < j.1 + 1}) = #({a ∈ p.2 | a.1 < j.1}) + 1 := by
          rw [hdiff]
          simp only [hj, ↓reduceIte]
          exact card_insert_of_notMem (fun h ↦ lt_irrefl j.1 (mem_filter.mp h).2)
        refine lt_of_le_of_ne (hsorted.rel_get_of_lt (Fin.mk_lt_mk.mpr (by omega))) ?_
        intro heq
        have := hnodup.getElem_inj_iff.mp heq
        omega

theorem sum_rank_orderPres (n : ℕ) (hn : 1 ≤ n) :
    ∑ f ∈ orderPres n, rank f = n * (2 * n - 2).choose (n - 1) := by
  rw [← sum_fiberwise_of_maps_to (g := rank) (t := Icc 1 n)
    (fun f _ ↦ mem_Icc.mpr ⟨rank_pos hn f, rank_le f⟩)]
  have h1 : (∑ k ∈ Icc 1 n, ∑ f ∈ orderPres n with rank f = k, rank f) =
      ∑ k ∈ Icc 1 n, k * (n.choose k * (n - 1).choose (k - 1)) := by
    refine sum_congr rfl fun k hk ↦ ?_
    have hk' := mem_Icc.mp hk
    rw [sum_congr rfl (fun f hf ↦ (mem_filter.mp hf).2), sum_const, smul_eq_mul, mul_comm,
      card_orderPres_rank n k hn hk'.1 hk'.2]
  rw [h1]
  have h2 : ∀ k ∈ Icc 1 n, k * (n.choose k * (n - 1).choose (k - 1)) =
      n * ((n - 1).choose (k - 1) * (n - 1).choose (n - k)) := by
    intro k hk
    have hk' := mem_Icc.mp hk
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk'.1
    have hmul : (k' + 1) * (n' + 1).choose (k' + 1) = (n' + 1) * n'.choose k' :=
      (succ_mul_choose_eq' n' k').symm
    have hsymm : n'.choose k' = n'.choose (n' + 1 - (k' + 1)) := by
      rw [show n' + 1 - (k' + 1) = n' - k' by omega]
      exact (Nat.choose_symm (by omega : k' ≤ n')).symm
    calc (k' + 1) * ((n' + 1).choose (k' + 1) * (n' + 1 - 1).choose (k' + 1 - 1))
        = ((k' + 1) * (n' + 1).choose (k' + 1)) * n'.choose k' := by
          simp only [Nat.add_sub_cancel]; ring
      _ = (n' + 1) * (n'.choose k' * n'.choose k') := by rw [hmul]; ring
      _ = (n' + 1) * ((n' + 1 - 1).choose (k' + 1 - 1) *
            (n' + 1 - 1).choose (n' + 1 - (k' + 1))) := by
          simp only [Nat.add_sub_cancel]; rw [← hsymm]
  rw [sum_congr rfl h2, ← mul_sum]
  congr 1
  have hshift : ∑ k ∈ Icc 1 n, (n - 1).choose (k - 1) * (n - 1).choose (n - k) =
      ∑ j ∈ range n, (n - 1).choose j * (n - 1).choose (n - 1 - j) := by
    refine sum_nbij' (M := ℕ) (· - 1) (· + 1) (fun k hk ↦ ?_) (fun j hj ↦ ?_) (fun k hk ↦ ?_)
      (fun j hj ↦ ?_) (fun k hk ↦ ?_)
    · simp only [mem_Icc, mem_range] at hk ⊢; omega
    · simp only [mem_range, mem_Icc] at hj ⊢; omega
    · simp only [mem_Icc] at hk; omega
    · simp
    · simp only [mem_Icc] at hk; rw [show n - 1 - (k - 1) = n - k by omega]
  rw [hshift, show n = (n - 1) + 1 by omega]
  simp only [Nat.add_sub_cancel]
  rw [result_1_1_i]
  congr 1; omega

theorem sum_rank_mul_sub_one_orderPres (n : ℕ) (hn : 2 ≤ n) :
    ∑ f ∈ orderPres n, rank f * (rank f - 1) =
      n * (n - 1) * (2 * n - 3).choose (n - 2) := by
  rw [← sum_fiberwise_of_maps_to (g := rank) (t := Icc 1 n)
    (fun f _ ↦ mem_Icc.mpr ⟨rank_pos (by omega) f, rank_le f⟩)]
  have h1 : (∑ k ∈ Icc 1 n, ∑ f ∈ orderPres n with rank f = k, rank f * (rank f - 1)) =
      ∑ k ∈ Icc 2 n, k * (k - 1) * (n.choose k * (n - 1).choose (k - 1)) := by
    rw [← add_sum_erase _ _ (mem_Icc.mpr ⟨le_rfl, by omega⟩ : 1 ∈ Icc 1 n)]
    have hzero : (∑ f ∈ orderPres n with rank f = 1, rank f * (rank f - 1)) = 0 := by
      refine sum_eq_zero fun f hf ↦ ?_
      rw [(mem_filter.mp hf).2]; simp
    rw [hzero, zero_add]
    have herase : (Icc 1 n).erase 1 = Icc 2 n := by
      ext k; simp only [mem_erase, mem_Icc]; omega
    rw [herase]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk' := mem_Icc.mp hk
    rw [sum_congr rfl (fun f hf ↦ by rw [(mem_filter.mp hf).2]), sum_const, smul_eq_mul,
      mul_comm, card_orderPres_rank n k (by omega) (by omega) hk'.2]
  rw [h1]
  have h2 : ∀ k ∈ Icc 2 n, k * (k - 1) * (n.choose k * (n - 1).choose (k - 1)) =
      n * (n - 1) * ((n - 2).choose (k - 2) * (n - 1).choose (n - k)) := by
    intro k hk
    have hk' := mem_Icc.mp hk
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ n)
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk'.1
    have hmul1 : (k' + 2) * (n' + 2).choose (k' + 2) = (n' + 2) * (n' + 1).choose (k' + 1) :=
      (succ_mul_choose_eq' (n' + 1) (k' + 1)).symm
    have hmul2 : (k' + 1) * (n' + 1).choose (k' + 1) = (n' + 1) * n'.choose k' :=
      (succ_mul_choose_eq' n' k').symm
    have hsymm : (n' + 1).choose (k' + 1) = (n' + 1).choose (n' + 2 - (k' + 2)) := by
      rw [show n' + 2 - (k' + 2) = (n' + 1) - (k' + 1) by omega]
      exact (Nat.choose_symm (by omega : k' + 1 ≤ n' + 1)).symm
    calc (k' + 2) * (k' + 2 - 1) * ((n' + 2).choose (k' + 2) * (n' + 2 - 1).choose (k' + 2 - 1))
        = (k' + 2) * (n' + 2).choose (k' + 2) * ((k' + 1) * (n' + 1).choose (k' + 1)) := by
          rw [show k' + 2 - 1 = k' + 1 by omega, show n' + 2 - 1 = n' + 1 by omega]; ring
      _ = (n' + 2) * (n' + 1).choose (k' + 1) * ((n' + 1) * n'.choose k') := by
          rw [hmul1, hmul2]
      _ = (n' + 2) * (n' + 2 - 1) *
            ((n' + 2 - 2).choose (k' + 2 - 2) * (n' + 2 - 1).choose (n' + 2 - (k' + 2))) := by
          rw [show n' + 2 - 1 = n' + 1 by omega, show n' + 2 - 2 = n' by omega,
            show k' + 2 - 2 = k' by omega, ← hsymm]; ring
  rw [sum_congr rfl h2, ← mul_sum]
  congr 1
  have hshift : ∑ k ∈ Icc 2 n, (n - 2).choose (k - 2) * (n - 1).choose (n - k) =
      ∑ j ∈ range (n - 1), (n - 2).choose j * (n - 1).choose (n - 2 - j) := by
    refine sum_nbij' (M := ℕ) (· - 2) (· + 2) (fun k hk ↦ ?_) (fun j hj ↦ ?_) (fun k hk ↦ ?_)
      (fun j hj ↦ ?_) (fun k hk ↦ ?_)
    · simp only [mem_Icc, mem_range] at hk ⊢; omega
    · simp only [mem_range, mem_Icc] at hj ⊢; omega
    · simp only [mem_Icc] at hk; omega
    · simp
    · simp only [mem_Icc] at hk; rw [show n - 2 - (k - 2) = n - k by omega]
  rw [hshift, show n - 1 = (n - 2) + 1 by omega, result_1_1_i]
  congr 1; omega

/-- **Lemma 2.1 (mean).** For `n ≥ 1`, the mean rank on `𝒪_n` is `n² / (2n - 1)`. -/
theorem lemma_2_1_mean (n : ℕ) (hn : 1 ≤ n) :
    (∑ f ∈ orderPres n, (rank f : ℚ)) / #(orderPres n) = (n : ℚ) ^ 2 / (2 * n - 1) := by
  rw [← Nat.cast_sum, sum_rank_orderPres n hn, result_1_2 n hn]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hmul : (m + 1) * (2 * (m + 1) - 1).choose m = (2 * m + 1) * (2 * (m + 1) - 2).choose m := by
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
      show 2 * (m + 1) - 2 = 2 * m by omega]
    have h1 := succ_mul_choose_eq' (2 * m) m
    have h2 : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
      rw [show 2 * m + 1 = m + (m + 1) by omega, Nat.choose_symm_add]
    rw [h2] at h1
    exact h1.symm
  have hc : (0 : ℚ) < (2 * (m + 1) - 1).choose (m + 1 - 1) := by
    exact_mod_cast Nat.choose_pos (by omega : m + 1 - 1 ≤ 2 * (m + 1) - 1)
  have hq : ((m : ℚ) + 1) * ((2 * (m + 1) - 1).choose m : ℚ) =
      (2 * m + 1) * ((2 * (m + 1) - 2).choose m : ℚ) := by
    exact_mod_cast hmul
  rw [Nat.add_sub_cancel] at hc ⊢
  push_cast
  rw [div_eq_div_iff hc.ne' (by linarith)]
  linear_combination -(m + 1 : ℚ) * hq

/-- **Lemma 2.1 (variance).** For `n ≥ 1`, the variance of the rank on `𝒪_n` is
`n²(n - 1) / (2(2n - 1)²)`. -/
theorem lemma_2_1_variance (n : ℕ) (hn : 1 ≤ n) :
    (∑ f ∈ orderPres n, ((rank f : ℚ) - (n : ℚ) ^ 2 / (2 * n - 1)) ^ 2) / #(orderPres n) =
      (n : ℚ) ^ 2 * (n - 1) / (2 * (2 * n - 1) ^ 2) := by
  have hmean := lemma_2_1_mean n hn
  set μ : ℚ := (n : ℚ) ^ 2 / (2 * n - 1)
  have hN_pos : (0 : ℚ) < #(orderPres n) := by
    rw [result_1_2 n hn]
    exact_mod_cast Nat.choose_pos (by omega : n - 1 ≤ 2 * n - 1)
  have hexp : ∑ f ∈ orderPres n, ((rank f : ℚ) - μ) ^ 2 =
      (∑ f ∈ orderPres n, (rank f : ℚ) ^ 2) - 2 * μ * (∑ f ∈ orderPres n, (rank f : ℚ)) +
        #(orderPres n) * μ ^ 2 := by
    simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
      sum_const, nsmul_eq_mul]
    ring
  have hmean_sum : ∑ f ∈ orderPres n, (rank f : ℚ) = #(orderPres n) * μ := by
    rw [← hmean, mul_div_cancel₀ _ hN_pos.ne']
  have hsq : ∑ f ∈ orderPres n, (rank f : ℚ) ^ 2 =
      #(orderPres n) * ((n : ℚ) ^ 2 * (n + 1) / (2 * (2 * n - 1))) := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · have hcard1 : #(orderPres 1) = 1 := by rw [result_1_2 1 le_rfl]; decide
      have h1 : ∀ f ∈ orderPres 1, rank f = 1 := fun f _ ↦ by
        have := rank_pos le_rfl f; have := rank_le f; omega
      rw [sum_congr rfl fun f hf ↦ by rw [h1 f hf]]
      simp only [Nat.cast_one, one_pow, sum_const, nsmul_eq_mul, mul_one, hcard1]
      norm_num
    · have h2 := sum_rank_mul_sub_one_orderPres n hn2
      have h2q : ∑ f ∈ orderPres n, ((rank f : ℚ) * (rank f - 1)) =
          n * (n - 1) * ((2 * n - 3).choose (n - 2) : ℚ) := by
        have h' : ∀ f ∈ orderPres n, (rank f : ℚ) * (rank f - 1) =
            ((rank f * (rank f - 1) : ℕ) : ℚ) := fun f _ ↦ by
          rw [Nat.cast_mul, Nat.cast_sub (rank_pos hn f)]; simp
        rw [sum_congr rfl h', ← Nat.cast_sum, h2]
        push_cast
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have hsq_eq : ∑ f ∈ orderPres n, (rank f : ℚ) ^ 2 =
          (∑ f ∈ orderPres n, (rank f : ℚ) * (rank f - 1)) +
            ∑ f ∈ orderPres n, (rank f : ℚ) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun f _ ↦ by ring
      rw [hsq_eq, h2q, hmean_sum, result_1_2 n hn]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn2
      have hm1 : (2 * m + 2) * (2 * m + 1).choose m = (m + 1) * (2 * m + 2).choose (m + 1) :=
        succ_mul_choose_eq' (2 * m + 1) m
      have hm2 : (2 * m + 3) * (2 * m + 2).choose (m + 1) =
          (m + 2) * (2 * m + 3).choose (m + 1) := by
        have h := succ_mul_choose_eq' (2 * m + 2) (m + 1)
        have hsymm : (2 * m + 3).choose (m + 2) = (2 * m + 3).choose (m + 1) := by
          rw [show 2 * m + 3 = (m + 1) + (m + 2) by omega, Nat.choose_symm_add]
        rw [show 2 * m + 2 + 1 = 2 * m + 3 by omega,
          show m + 1 + 1 = m + 2 by omega, hsymm] at h
        exact h
      have hq1 : (2 * (m : ℚ) + 2) * ((2 * m + 1).choose m : ℚ) =
          (m + 1) * ((2 * m + 2).choose (m + 1) : ℚ) := by exact_mod_cast hm1
      have hq2 : (2 * (m : ℚ) + 3) * ((2 * m + 2).choose (m + 1) : ℚ) =
          (m + 2) * ((2 * m + 3).choose (m + 1) : ℚ) := by exact_mod_cast hm2
      have hcomb : 2 * (2 * (m : ℚ) + 3) * ((2 * m + 1).choose m : ℚ) =
          (m + 2) * ((2 * m + 3).choose (m + 1) : ℚ) := by
        calc 2 * (2 * (m : ℚ) + 3) * ((2 * m + 1).choose m : ℚ)
            = (2 * (m : ℚ) + 3) * ((2 * (m : ℚ) + 2) * ((2 * m + 1).choose m : ℚ)) / (m + 1) := by
              field_simp
          _ = (2 * (m : ℚ) + 3) * ((m + 1) * ((2 * m + 2).choose (m + 1) : ℚ)) / (m + 1) := by
              rw [hq1]
          _ = (2 * (m : ℚ) + 3) * ((2 * m + 2).choose (m + 1) : ℚ) := by field_simp
          _ = (m + 2) * ((2 * m + 3).choose (m + 1) : ℚ) := hq2
      rw [show 2 * (m + 2) - 3 = 2 * m + 1 by omega, show m + 2 - 2 = m by omega,
        show 2 * (m + 2) - 1 = 2 * m + 3 by omega, show m + 2 - 1 = m + 1 by omega]
      have hn_eq : ((m + Nat.succ 1 : ℕ) : ℚ) = m + 2 := by push_cast; ring
      dsimp only [μ]
      rw [hn_eq, show 2 * ((m : ℚ) + 2) - 1 = 2 * m + 3 by ring]
      field_simp
      linear_combination ((m : ℚ) + 1) * hcomb
  rw [hexp, hsq, hmean_sum, div_eq_iff hN_pos.ne']
  have h2n : (2 * (n : ℚ) - 1) ≠ 0 := by
    have : (1 : ℚ) ≤ n := by exact_mod_cast hn
    linarith
  dsimp only [μ]
  field_simp
  ring

/-- **Lemma 2.1 (standard deviation).** For `n ≥ 1`, the standard deviation of the rank on `𝒪_n`
is `n √(n - 1) / (√2 (2n - 1))`. -/
theorem lemma_2_1_stdDev (n : ℕ) (hn : 1 ≤ n) :
    Real.sqrt ((∑ f ∈ orderPres n, ((rank f : ℝ) - (n : ℝ) ^ 2 / (2 * n - 1)) ^ 2) /
        #(orderPres n)) =
      (n : ℝ) * Real.sqrt (n - 1) / (Real.sqrt 2 * (2 * n - 1)) := by
  have hv := congrArg (Rat.cast (K := ℝ)) (lemma_2_1_variance n hn)
  have hv' : (∑ f ∈ orderPres n, ((rank f : ℝ) - (n : ℝ) ^ 2 / (2 * n - 1)) ^ 2) /
      #(orderPres n) = (n : ℝ) ^ 2 * (n - 1) / (2 * (2 * n - 1) ^ 2) := by
    simpa [Rat.cast_sum] using hv
  rw [hv']
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hrew : (n : ℝ) ^ 2 * (n - 1) / (2 * (2 * n - 1) ^ 2) =
      ((n : ℝ) / (2 * n - 1)) ^ 2 * ((n - 1) / 2) := by
    have h2n : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg (by positivity) (by linarith)),
    Real.sqrt_div (by linarith)]
  have h2n : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp

/-! ### Subdiagonal and superdiagonal maps -/

/-- Maps `Fin m → Fin (m + 1)` that are monotone and strictly subdiagonal (`f i < i + 1`). -/
def subDiag (m : ℕ) : Finset (Fin m → Fin (m + 1)) :=
  {g | (∀ i j, i ≤ j → g i ≤ g j) ∧ ∀ i : Fin m, (g i).1 < i.1 + 1}

@[simp]
theorem mem_subDiag {m : ℕ} {g : Fin m → Fin (m + 1)} :
    g ∈ subDiag m ↔ (∀ i j, i ≤ j → g i ≤ g j) ∧ ∀ i : Fin m, (g i).1 < i.1 + 1 := by
  simp [subDiag]

/-- Maps `Fin m → Fin (m + 1)` that are monotone and strictly superdiagonal (`i < f i`). -/
def superDiag (m : ℕ) : Finset (Fin m → Fin (m + 1)) :=
  {g | (∀ i j, i ≤ j → g i ≤ g j) ∧ ∀ i : Fin m, i.1 < (g i).1}

theorem card_subDiag (m : ℕ) : #(subDiag m) = catalan m := by
  rw [← card_indecomposable_decOrderPres m]
  refine card_nbij'
    (fun g i ↦ if h : i.1 = 0 then ⟨0, Nat.succ_pos m⟩
      else ⟨(g ⟨i.1 - 1, by omega⟩).1, by
        have := (g ⟨i.1 - 1, by omega⟩).isLt; omega⟩)
    (fun f i ↦ ⟨(f ⟨i.1 + 1, by omega⟩).1, by
      have := (f ⟨i.1 + 1, by omega⟩).isLt; omega⟩)
    (fun g hg ↦ ?_) (fun f hf ↦ ?_) (fun g hg ↦ ?_) (fun f hf ↦ ?_)
  · simp only [mem_coe, subDiag, mem_filter, mem_univ, true_and] at hg
    obtain ⟨hg_mono, hg_sub⟩ := hg
    simp only [mem_coe, mem_filter, mem_decOrderPres]
    have hf_mono : Monotone (fun i : Fin (m + 1) ↦
        if h : i.1 = 0 then (⟨0, Nat.succ_pos m⟩ : Fin (m + 1))
        else ⟨(g ⟨i.1 - 1, by omega⟩).1, by
          have := (g ⟨i.1 - 1, by omega⟩).isLt; omega⟩) := by
      intro i1 i2 hi
      dsimp only
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact Fin.zero_le _
      · omega
      · exact Fin.mk_le_mk.mpr (hg_mono _ _ (Fin.mk_le_mk.mpr (by omega)))
    refine ⟨⟨hf_mono, fun i ↦ ?_⟩, ?_⟩
    · split_ifs with h0
      · exact Fin.mk_le_mk.mpr (by omega)
      · have hsub : (g ⟨i.1 - 1, by omega⟩).1 < (⟨i.1 - 1, by omega⟩ : Fin m).1 + 1 :=
          hg_sub ⟨i.1 - 1, by omega⟩
        change (g ⟨i.1 - 1, by omega⟩).1 ≤ i.1
        dsimp only at hsub
        omega
    · rw [numOrbits_eq_card_fix hf_mono, card_eq_one]
      refine ⟨0, eq_singleton_iff_unique_mem.mpr ⟨by simp, fun i hi ↦ ?_⟩⟩
      simp only [mem_filter, mem_univ, true_and] at hi
      by_contra h0
      have h0' : i.1 ≠ 0 := Fin.val_ne_of_ne h0
      rw [dite_eq_right (fun h ↦ absurd h h0')] at hi
      rw [Fin.ext_iff] at hi
      have hsub := hg_sub ⟨i.1 - 1, by omega⟩
      dsimp only at hi hsub
      omega
  · simp only [mem_coe, mem_filter, mem_decOrderPres] at hf
    obtain ⟨⟨hf_mono, hf_dec⟩, horb⟩ := hf
    rw [numOrbits_eq_card_fix hf_mono, card_eq_one] at horb
    obtain ⟨p, hp⟩ := horb
    have h0_mem : (0 : Fin (m + 1)) ∈ ({i | f i = i} : Finset (Fin (m + 1))) := by
      simp only [mem_filter, mem_univ, true_and, Fin.ext_iff]
      have hdec0 : (f 0).1 ≤ (0 : Fin (m + 1)).1 := hf_dec 0
      rw [Fin.val_zero] at hdec0 ⊢
      omega
    have hp0 : p = 0 := by
      have := hp ▸ h0_mem; simp at this; exact this.symm
    simp only [mem_coe, subDiag, mem_filter, mem_univ, true_and]
    refine ⟨fun i j hij ↦ Fin.mk_le_mk.mpr (hf_mono (Fin.mk_le_mk.mpr (by omega))), fun i ↦ ?_⟩
    have hle := hf_dec ⟨i.1 + 1, by omega⟩
    have hne : f ⟨i.1 + 1, by omega⟩ ≠ ⟨i.1 + 1, by omega⟩ := by
      intro heq
      have hmem : (⟨i.1 + 1, by omega⟩ : Fin (m + 1)) ∈ ({j | f j = j} : Finset (Fin (m + 1))) := by
        simp [heq]
      rw [hp, hp0, mem_singleton, Fin.ext_iff] at hmem
      simp at hmem
    have hle' : (f ⟨i.1 + 1, by omega⟩).1 ≤ i.1 + 1 := hle
    have hne' : (f ⟨i.1 + 1, by omega⟩).1 ≠ i.1 + 1 := Fin.val_ne_of_ne hne
    omega
  · ext i
    simp
  · simp only [mem_coe, mem_filter, mem_decOrderPres] at hf
    obtain ⟨⟨-, hf_dec⟩, -⟩ := hf
    ext i
    by_cases h0 : i.1 = 0
    · have hi0 : i = 0 := Fin.ext h0
      subst hi0
      have hdec0 : (f 0).1 ≤ (0 : Fin (m + 1)).1 := hf_dec 0
      rw [Fin.val_zero] at hdec0
      simp only [Fin.val_zero, ↓reduceDIte]
      omega
    · have heq : (⟨i.1 - 1 + 1, by omega⟩ : Fin (m + 1)) = i :=
        Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0))
      simp only [dite_eq_right (fun h ↦ absurd h h0), heq]

theorem card_superDiag (m : ℕ) : #(superDiag m) = catalan m := by
  rw [← card_subDiag m]
  refine card_nbij'
    (fun g i ↦ ⟨m - (g ⟨m - 1 - i.1, by omega⟩).1, by omega⟩)
    (fun g i ↦ ⟨m - (g ⟨m - 1 - i.1, by omega⟩).1, by omega⟩)
    (fun g hg ↦ ?_) (fun g hg ↦ ?_) (fun g hg ↦ ?_) (fun g hg ↦ ?_)
  · simp only [mem_coe, superDiag, mem_filter, mem_univ, true_and] at hg
    simp only [mem_coe, subDiag, mem_filter, mem_univ, true_and]
    refine ⟨fun i j hij ↦ Fin.mk_le_mk.mpr ?_, fun i ↦ ?_⟩
    · have h1 := hg.1 ⟨m - 1 - j.1, by omega⟩ ⟨m - 1 - i.1, by omega⟩ (Fin.mk_le_mk.mpr (by omega))
      have h1' : (g ⟨m - 1 - j.1, by omega⟩).1 ≤ (g ⟨m - 1 - i.1, by omega⟩).1 := h1
      omega
    · have h2 := hg.2 ⟨m - 1 - i.1, by omega⟩
      dsimp only at h2 ⊢
      omega
  · simp only [mem_coe, subDiag, mem_filter, mem_univ, true_and] at hg
    simp only [mem_coe, superDiag, mem_filter, mem_univ, true_and]
    refine ⟨fun i j hij ↦ Fin.mk_le_mk.mpr ?_, fun i ↦ ?_⟩
    · have h1 := hg.1 ⟨m - 1 - j.1, by omega⟩ ⟨m - 1 - i.1, by omega⟩ (Fin.mk_le_mk.mpr (by omega))
      have h1' : (g ⟨m - 1 - j.1, by omega⟩).1 ≤ (g ⟨m - 1 - i.1, by omega⟩).1 := h1
      omega
    · have h2 := hg.2 ⟨m - 1 - i.1, by omega⟩
      dsimp only at h2 ⊢
      omega
  · ext i
    dsimp only
    have hi := i.isLt
    have hlt := (g i).isLt
    have heq : (⟨m - 1 - (m - 1 - i.1), by omega⟩ : Fin m) = i := Fin.ext (by dsimp only; omega)
    rw [heq]
    omega
  · ext i
    dsimp only
    have hi := i.isLt
    have hlt := (g i).isLt
    have heq : (⟨m - 1 - (m - 1 - i.1), by omega⟩ : Fin m) = i := Fin.ext (by dsimp only; omega)
    rw [heq]
    omega

/-! ### Orbit counts on `𝒪_n`, Theorem 2.11, and Theorem 2.12 -/

/-- Order-preserving self-maps on `Fin m` with `m - 1` fixed and exactly `k` fixed points. -/
def orderPresFixEnd (m k : ℕ) : Finset (Fin m → Fin m) :=
  (orderPres m).filter fun f ↦
    (∀ h : 0 < m, f ⟨m - 1, Nat.sub_lt h Nat.zero_lt_one⟩ = ⟨m - 1, Nat.sub_lt h Nat.zero_lt_one⟩) ∧
      #{i : Fin m | f i = i} = k

@[simp]
theorem mem_orderPresFixEnd {m k : ℕ} {f : Fin m → Fin m} :
    f ∈ orderPresFixEnd m k ↔
      Monotone f ∧
        (∀ h : 0 < m, f ⟨m - 1, Nat.sub_lt h Nat.zero_lt_one⟩ =
          ⟨m - 1, Nat.sub_lt h Nat.zero_lt_one⟩) ∧
        #{i : Fin m | f i = i} = k := by
  simp [orderPresFixEnd, mem_orderPres]

theorem no_fixed_gt_lt {n : ℕ} (f : Fin n → Fin n) (hf : Monotone f) (p : Fin n)
    (hno : ∀ j : Fin n, p < j → f j ≠ j) :
    ∀ j : Fin n, p < j → f j < j := by
  intro j hj
  by_contra hge
  have hgt : j < f j := lt_of_le_of_ne (not_lt.mp hge) (hno j hj).symm
  have hmax : ∀ m : ℕ, j.1 ≤ m → ∀ hm : m < n, m < (f ⟨m, hm⟩).1 := by
    intro m hjm hm
    induction m, hjm using Nat.le_induction with
    | base => exact hgt
    | succ m hm_ge ih =>
      have hm_lt : m < n := by omega
      have h1 : m < (f ⟨m, hm_lt⟩).1 := ih hm_lt
      have h2 : f ⟨m, hm_lt⟩ ≤ f ⟨m + 1, hm⟩ := hf (Fin.mk_le_mk.mpr (by omega))
      have hne : f ⟨m + 1, hm⟩ ≠ ⟨m + 1, hm⟩ :=
        hno ⟨m + 1, hm⟩ (Fin.mk_lt_mk.mpr (by omega))
      have hne' : (f ⟨m + 1, hm⟩).1 ≠ m + 1 := fun h ↦ hne (Fin.ext h)
      have h2' : (f ⟨m, hm_lt⟩).1 ≤ (f ⟨m + 1, hm⟩).1 := h2
      omega
  have hn1 := hmax (n - 1) (by omega) (by omega)
  have := (f ⟨n - 1, by omega⟩).isLt
  omega

theorem no_fixed_prefix_gt {n : ℕ} (f : Fin n → Fin n) (hf : Monotone f) (p : Fin n)
    (hp : f p = p) (hno : ∀ j : Fin n, j < p → f j ≠ j) :
    ∀ j : Fin n, j < p → j < f j := by
  intro j hjp
  by_contra hle
  have hlt : f j < j := lt_of_le_of_ne (not_lt.mp hle) (hno j hjp)
  induction hj : j.1 using Nat.strong_induction_on generalizing j with
  | ind m ih =>
    subst hj
    rcases Nat.eq_zero_or_pos j.1 with h0 | hpos
    · have : (f j).1 < 0 := h0 ▸ hlt; omega
    · have hprev_lt : (⟨j.1 - 1, by omega⟩ : Fin n) < p := Fin.mk_lt_mk.mpr (by omega)
      have hprev_gt : j.1 - 1 < (f ⟨j.1 - 1, by omega⟩).1 := by
        by_contra hprev_le
        have hprev_lt' : f ⟨j.1 - 1, by omega⟩ < ⟨j.1 - 1, by omega⟩ :=
          lt_of_le_of_ne (not_lt.mp hprev_le) (hno _ hprev_lt)
        exact ih (j.1 - 1) (by omega) ⟨j.1 - 1, by omega⟩ hprev_lt hprev_le hprev_lt' rfl
      have hmono : f ⟨j.1 - 1, by omega⟩ ≤ f j := hf (Fin.mk_le_mk.mpr (by omega))
      have hmono' : (f ⟨j.1 - 1, by omega⟩).1 ≤ (f j).1 := hmono
      have hlt' : (f j).1 < j.1 := hlt
      omega

theorem card_orderPresFixEnd_one (p : ℕ) :
    #(orderPresFixEnd (p + 1) 1) = catalan p := by
  rw [← card_superDiag p]
  refine card_nbij'
    (fun f i ↦ f ⟨i.1, by omega⟩)
    (fun g i ↦ if h : i.1 < p then g ⟨i.1, h⟩ else ⟨p, by omega⟩)
    (fun f hf ↦ ?_) (fun g hg ↦ ?_) (fun f hf ↦ ?_) (fun g hg ↦ ?_)
  · simp only [mem_coe, orderPresFixEnd, mem_filter, mem_orderPres] at hf
    obtain ⟨hf_mono, hfix, hcard1⟩ := hf
    simp only [mem_coe, superDiag, mem_filter, mem_univ, true_and]
    refine ⟨fun i j hij ↦ hf_mono (Fin.mk_le_mk.mpr hij), fun i ↦ ?_⟩
    have hno : ∀ j : Fin (p + 1), j < ⟨p, by omega⟩ → f j ≠ j := by
      intro j hjp heq
      have hsub : ({⟨p, by omega⟩, j} : Finset (Fin (p + 1))) ⊆
          univ.filter fun x ↦ f x = x := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        simp only [mem_filter, mem_univ, true_and]
        rcases hx with rfl | rfl
        · exact hfix (Nat.succ_pos p)
        · exact heq
      have hne : (⟨p, by omega⟩ : Fin (p + 1)) ≠ j := Fin.ne_of_gt hjp
      have h2 := card_le_card hsub
      rw [card_pair hne, hcard1] at h2
      omega
    exact no_fixed_prefix_gt f hf_mono ⟨p, by omega⟩ (hfix (Nat.succ_pos p)) hno
      ⟨i.1, by omega⟩ (Fin.mk_lt_mk.mpr i.isLt)
  · simp only [mem_coe, superDiag, mem_filter, mem_univ, true_and] at hg
    obtain ⟨hg_mono, hg_sup⟩ := hg
    simp only [mem_coe, orderPresFixEnd, mem_filter, mem_orderPres]
    refine ⟨fun i1 i2 hi ↦ ?_, fun _ ↦ ?_, ?_⟩
    · dsimp only
      split_ifs with h1 h2 h2
      · exact hg_mono _ _ (Fin.mk_le_mk.mpr hi)
      · exact Fin.mk_le_mk.mpr (by have := (g ⟨i1.1, h1⟩).isLt; omega)
      · omega
      · exact le_rfl
    · simp only [Nat.add_sub_cancel, lt_self_iff_false, ↓reduceDIte]
    · have heq : ({i : Fin (p + 1) | (if h : i.1 < p then g ⟨i.1, h⟩ else ⟨p, by omega⟩) = i} :
          Finset (Fin (p + 1))) = {⟨p, by omega⟩} := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        split_ifs with h
        · constructor
          · intro heq
            have hsup := hg_sup ⟨i.1, h⟩
            have : (g ⟨i.1, h⟩).1 = i.1 := congr_arg Fin.val heq
            dsimp only at this hsup
            omega
          · intro heq
            have : i.1 = p := congr_arg Fin.val heq
            omega
        · constructor
          · intro _; ext; dsimp only; omega
          · intro h'; subst h'; rfl
      rw [heq, card_singleton]
  · ext i
    dsimp only
    split_ifs with h
    · rfl
    · simp only [mem_coe, orderPresFixEnd, mem_filter, mem_orderPres] at hf
      have hi : i = ⟨p, Nat.lt_succ_self p⟩ := Fin.ext (by have := i.isLt; dsimp only; omega)
      have hfix := hf.2.1 (Nat.succ_pos p)
      simp only [Nat.add_sub_cancel] at hfix
      rw [hi, hfix]
  · ext i
    dsimp only
    simp only [i.isLt, ↓reduceDIte]

private lemma gap_prefix_lt {m : ℕ} (g : Fin m → Fin (m + 2)) (hg : Monotone g)
    (hne : ∀ i : Fin m, (g i).1 ≠ i.1 + 1) {i j : Fin m} (hij : i ≤ j)
    (hj : (g j).1 < j.1 + 1) : (g i).1 < i.1 + 1 := by
  by_contra hge
  have hgt : i.1 + 1 < (g i).1 := lt_of_le_of_ne (not_lt.mp hge) (hne i).symm
  have hind : ∀ t : ℕ, i.1 ≤ t → ∀ ht : t < m, t + 1 < (g ⟨t, ht⟩).1 := by
    intro t hit ht
    induction t, hit using Nat.le_induction with
    | base => exact hgt
    | succ t ht_ge ih =>
      have ht_lt : t < m := by omega
      have h1 := ih ht_lt
      have h2 : (g ⟨t, ht_lt⟩).1 ≤ (g ⟨t + 1, ht⟩).1 := hg (Fin.mk_le_mk.mpr (by omega))
      have hne' := hne ⟨t + 1, ht⟩
      dsimp only at hne'
      omega
  have := hind j.1 hij j.isLt
  have hcongr : (⟨j.1, j.isLt⟩ : Fin m) = j := Fin.ext rfl
  rw [hcongr] at this
  omega

theorem card_filter_lt_fin (m a : ℕ) (ha : a ≤ m) :
    #(univ.filter fun j : Fin m ↦ j.1 < a) = a := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · obtain rfl : a = 0 := Nat.le_zero.mp ha
    simp
  rw [← card_range a]
  refine card_nbij' (fun j ↦ j.1) (fun k ↦ if h : k < m then ⟨k, h⟩ else ⟨0, hm_pos⟩)
    (fun j hj ↦ ?_) (fun k hk ↦ ?_) (fun j hj ↦ ?_) (fun k hk ↦ ?_)
  · simp only [mem_coe, mem_filter, mem_univ, true_and] at hj
    simpa [mem_coe, mem_range] using hj
  · simp only [mem_coe, mem_range] at hk
    have hkm : k < m := by omega
    simp only [mem_coe, mem_filter, mem_univ, true_and, hkm, ↓reduceDIte]
    rw [card_range]; exact hk
  · simp only [mem_coe, mem_filter, mem_univ, true_and] at hj
    simp only [j.isLt, ↓reduceDIte]
  · simp only [mem_coe, mem_range] at hk
    have hkm : k < m := by omega
    simp only [hkm, ↓reduceDIte]

private lemma gap_prefix_eq {m : ℕ} (g : Fin m → Fin (m + 2)) (hg_mono : Monotone g)
    (hg_ne : ∀ i : Fin m, (g i).1 ≠ i.1 + 1) :
    (univ.filter fun i : Fin m ↦ (g i).1 < i.1 + 1) =
      univ.filter fun i : Fin m ↦ i.1 < #{j : Fin m | (g j).1 < j.1 + 1} := by
  set a := #{j : Fin m | (g j).1 < j.1 + 1}
  ext i
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro hi
    have hsub : (univ.filter fun j : Fin m ↦ j.1 < i.1 + 1) ⊆
        univ.filter fun j : Fin m ↦ (g j).1 < j.1 + 1 := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      exact gap_prefix_lt g hg_mono hg_ne (Fin.mk_le_mk.mpr (by omega)) hi
    have hle := card_le_card hsub
    rw [card_filter_lt_fin m (i.1 + 1) i.isLt] at hle
    omega
  · intro hi
    by_contra hge
    have hsub : (univ.filter fun j : Fin m ↦ (g j).1 < j.1 + 1) ⊆
        univ.filter fun j : Fin m ↦ j.1 < i.1 := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      by_contra hij
      exact absurd (gap_prefix_lt g hg_mono hg_ne (Fin.mk_le_mk.mpr (not_lt.mp hij)) hj) hge
    have hle := card_le_card hsub
    rw [card_filter_lt_fin m i.1 i.isLt.le] at hle
    omega

theorem card_gap_no_fixed (m : ℕ) :
    #((univ : Finset (Fin m → Fin (m + 2))).filter fun g ↦
      Monotone g ∧ ∀ i : Fin m, (g i).1 ≠ i.1 + 1) = catalan (m + 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rw [filter_eq_self.mpr fun g _ ↦ ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩,
      card_univ, Fintype.card_fun, Fintype.card_fin]
    simp
  classical
  have hsum : catalan (m + 1) = ∑ a ∈ range (m + 1), catalan a * catalan (m - a) := by
    rw [catalan_succ, Fin.sum_univ_eq_sum_range (fun a ↦ catalan a * catalan (m - a))]
  rw [hsum]
  have hprod : ∑ a ∈ range (m + 1), catalan a * catalan (m - a) =
      ∑ a ∈ range (m + 1), #(subDiag a) * #(superDiag (m - a)) := by
    refine sum_congr rfl fun a _ ↦ ?_
    rw [card_subDiag, card_superDiag]
  rw [hprod]
  simp_rw [← card_product]
  rw [card_eq_sum_card_fiberwise
    (f := fun g : Fin m → Fin (m + 2) ↦ #{i : Fin m | (g i).1 < i.1 + 1})
    (t := range (m + 1)) fun g _ ↦ mem_range.mpr (Nat.lt_succ_of_le (by
      simpa [card_fin] using card_le_univ ({i : Fin m | (g i).1 < i.1 + 1})))]
  refine sum_congr rfl fun a ha ↦ ?_
  rw [mem_range] at ha
  have ha_le : a ≤ m := by omega
  refine card_nbij'
    (fun g ↦
      ⟨fun i ↦ if hlt : (g ⟨i.1 % m, Nat.mod_lt _ hm_pos⟩).1 < a + 1
          then ⟨(g ⟨i.1 % m, Nat.mod_lt _ hm_pos⟩).1, hlt⟩ else 0,
       fun i ↦ if hlt : (g ⟨(a + i.1) % m, Nat.mod_lt _ hm_pos⟩).1 - (a + 1) < m - a + 1
          then ⟨(g ⟨(a + i.1) % m, Nat.mod_lt _ hm_pos⟩).1 - (a + 1), hlt⟩ else 0⟩)
    (fun p i ↦
      if h : i.1 < a then ⟨(p.1 ⟨i.1, h⟩).1, by have := (p.1 ⟨i.1, h⟩).isLt; omega⟩
      else if h2 : i.1 - a < m - a then
        ⟨a + 1 + (p.2 ⟨i.1 - a, h2⟩).1, by have := (p.2 ⟨i.1 - a, h2⟩).isLt; omega⟩
      else 0)
    (fun g hg ↦ ?_) (fun p hp ↦ ?_) (fun g hg ↦ ?_) (fun p hp ↦ ?_)
  · simp only [mem_coe, mem_filter, mem_univ, true_and] at hg
    obtain ⟨⟨hg_mono, hg_ne⟩, ha_eq⟩ := hg
    have hfilt_eq := gap_prefix_eq g hg_mono hg_ne
    rw [ha_eq] at hfilt_eq
    have hi_lt : ∀ i : Fin a, (g ⟨i.1 % m, Nat.mod_lt _ hm_pos⟩).1 < a + 1 := by
      intro i
      have hmod : i.1 % m = i.1 := Nat.mod_eq_of_lt (by omega)
      have hmem : (⟨i.1 % m, Nat.mod_lt _ hm_pos⟩ : Fin m) ∈
          univ.filter fun j : Fin m ↦ (g j).1 < j.1 + 1 := by
        rw [hfilt_eq]; simp only [mem_filter, mem_univ, true_and, hmod]; exact i.isLt
      simp only [mem_filter, mem_univ, true_and] at hmem; omega
    have hj_lt : ∀ i : Fin (m - a),
        (g ⟨(a + i.1) % m, Nat.mod_lt _ hm_pos⟩).1 - (a + 1) < m - a + 1 := by
      intro i; have := (g ⟨(a + i.1) % m, Nat.mod_lt _ hm_pos⟩).isLt; omega
    simp only [mem_coe, mem_product, subDiag, superDiag, mem_filter, mem_univ, true_and]
    refine ⟨⟨fun i1 i2 hi ↦ ?_, fun i ↦ ?_⟩, ⟨fun i1 i2 hi ↦ ?_, fun i ↦ ?_⟩⟩
    · have h1 := hi_lt i1
      have h2 := hi_lt i2
      simp only [h1, h2, ↓reduceDIte]
      simp only [Nat.mod_eq_of_lt (by omega : i1.1 < m), Nat.mod_eq_of_lt (by omega : i2.1 < m)]
      exact hg_mono (Fin.mk_le_mk.mpr hi)
    · have h1 := hi_lt i
      simp only [h1, ↓reduceDIte]
      have hmem : (⟨i.1, by omega⟩ : Fin m) ∈
          univ.filter fun j : Fin m ↦ (g j).1 < j.1 + 1 := by
        rw [hfilt_eq]; simp only [mem_filter, mem_univ, true_and]; exact i.isLt
      simp only [mem_filter, mem_univ, true_and] at hmem
      simpa [Nat.mod_eq_of_lt (by omega : i.1 < m)] using hmem
    · have h1 := hj_lt i1
      have h2 := hj_lt i2
      simp only [h1, h2, ↓reduceDIte]
      simp only [Nat.mod_eq_of_lt (by omega : a + i1.1 < m),
        Nat.mod_eq_of_lt (by omega : a + i2.1 < m)]
      exact Fin.mk_le_mk.mpr (Nat.sub_le_sub_right (hg_mono (Fin.mk_le_mk.mpr (by omega))) _)
    · have h1 := hj_lt i
      simp only [h1, ↓reduceDIte]
      have hnot : (⟨a + i.1, by omega⟩ : Fin m) ∉
          univ.filter fun j : Fin m ↦ (g j).1 < j.1 + 1 := by
        rw [hfilt_eq]; simp only [mem_filter, mem_univ, true_and]; omega
      simp only [mem_filter, mem_univ, true_and, not_lt] at hnot
      have hne := hg_ne ⟨a + i.1, by omega⟩
      dsimp only at hnot hne ⊢
      simp only [Nat.mod_eq_of_lt (by omega : a + i.1 < m)]
      omega
  · simp only [mem_coe, mem_product, subDiag, superDiag, mem_filter, mem_univ, true_and] at hp
    obtain ⟨⟨hu_mono, hu_sub⟩, ⟨hv_mono, hv_sup⟩⟩ := hp
    simp only [mem_coe, mem_filter, mem_univ, true_and]
    refine ⟨⟨fun i1 i2 hi ↦ ?_, fun i ↦ ?_⟩, ?_⟩
    · dsimp only
      split_ifs
      · exact Fin.mk_le_mk.mpr (hu_mono _ _ (Fin.mk_le_mk.mpr hi))
      · have hu1 := hu_sub ⟨i1.1, by assumption⟩; exact Fin.mk_le_mk.mpr (by omega)
      · omega
      · omega
      · exact Fin.mk_le_mk.mpr (by
          have : (p.2 ⟨i1.1 - a, by assumption⟩).1 ≤ (p.2 ⟨i2.1 - a, by assumption⟩).1 :=
            hv_mono _ _ (Fin.mk_le_mk.mpr (by omega))
          omega)
      · omega
      · omega
      · omega
      · exact le_rfl
    · split_ifs
      · have := hu_sub ⟨i.1, by assumption⟩; dsimp only at this ⊢; omega
      · have := hv_sup ⟨i.1 - a, by assumption⟩; dsimp only at this ⊢; omega
      · omega
    · have hfilt : (univ.filter fun i : Fin m ↦ (if h : i.1 < a then ⟨(p.1 ⟨i.1, h⟩).1, by
          have := (p.1 ⟨i.1, h⟩).isLt; omega⟩ else if h2 : i.1 - a < m - a then
          ⟨a + 1 + (p.2 ⟨i.1 - a, h2⟩).1, by have := (p.2 ⟨i.1 - a, h2⟩).isLt; omega⟩
          else (0 : Fin (m + 2))).1 < i.1 + 1) = univ.filter fun i : Fin m ↦ i.1 < a := by
        ext i; simp only [mem_filter, mem_univ, true_and]
        split_ifs
        · exact ⟨fun _ ↦ by assumption, fun _ ↦ hu_sub ⟨i.1, by assumption⟩⟩
        · have := hv_sup ⟨i.1 - a, by assumption⟩
          constructor <;> intro h' <;> dsimp only at h' this <;> omega
        · omega
      change #(univ.filter fun i : Fin m ↦ _) = a
      rw [hfilt, card_filter_lt_fin m a ha_le]
  · simp only [mem_coe, mem_filter, mem_univ, true_and] at hg
    obtain ⟨⟨hg_mono, hg_ne⟩, ha_eq⟩ := hg
    ext i
    dsimp only
    have hfilt_eq := gap_prefix_eq g hg_mono hg_ne
    rw [ha_eq] at hfilt_eq
    split_ifs with h1 h2 h3 h4
    · have hcongr : (⟨i.1 % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = i :=
        Fin.ext (Nat.mod_eq_of_lt i.isLt)
      simp only [hcongr]
    · have hmem : i ∈ univ.filter fun j : Fin m ↦ (g j).1 < j.1 + 1 := by
        rw [hfilt_eq]; simp only [mem_filter, mem_univ, true_and]; exact h1
      simp only [mem_filter, mem_univ, true_and] at hmem
      have hcongr : (⟨i.1 % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = i :=
        Fin.ext (Nat.mod_eq_of_lt i.isLt)
      simp only [hcongr] at h2
      omega
    · have hcongr : (⟨(a + (i.1 - a)) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = i :=
        Fin.ext ((Nat.mod_eq_of_lt (by omega : a + (i.1 - a) < m)).trans (by omega))
      simp only [hcongr]
      have hnot : i ∉ univ.filter fun j : Fin m ↦ (g j).1 < j.1 + 1 := by
        rw [hfilt_eq]; simp only [mem_filter, mem_univ, true_and]; exact h1
      simp only [mem_filter, mem_univ, true_and, not_lt] at hnot
      have hne := hg_ne i
      omega
    · omega
    · omega
  · simp only [mem_coe, mem_product, subDiag, superDiag, mem_filter, mem_univ, true_and] at hp
    obtain ⟨⟨hu_mono, hu_sub⟩, ⟨hv_mono, hv_sup⟩⟩ := hp
    ext1
    · ext i
      dsimp only
      have hmod : i.1 % m = i.1 := Nat.mod_eq_of_lt (by omega)
      have h1 : i.1 % m < a := by omega
      have hlt' : (p.1 ⟨i.1 % m, h1⟩).1 < a + 1 := (p.1 ⟨i.1 % m, h1⟩).isLt
      simp only [h1, ↓reduceDIte, hlt']
      exact congr_arg (fun k ↦ (p.1 k).1) (Fin.ext hmod)
    · ext i
      dsimp only
      have hmod : (a + i.1) % m = a + i.1 := Nat.mod_eq_of_lt (by omega)
      have h1 : ¬ (a + i.1) % m < a := by omega
      have h2 : (a + i.1) % m - a < m - a := by omega
      have hlt' : a + 1 + (p.2 ⟨(a + i.1) % m - a, h2⟩).1 - (a + 1) < m - a + 1 := by
        have := (p.2 ⟨(a + i.1) % m - a, h2⟩).isLt; omega
      simp only [h1, h2, ↓reduceDIte, hlt']
      have hcongr : (⟨(a + i.1) % m - a, h2⟩ : Fin (m - a)) = i := Fin.ext (by dsimp only; omega)
      rw [hcongr]
      omega

end Papers.arxiv_2611_15369
