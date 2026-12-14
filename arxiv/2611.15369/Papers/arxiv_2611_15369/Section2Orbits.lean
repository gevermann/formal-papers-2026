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

public import Papers.arxiv_2611_15369.Section2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Section 2 (Orbits, Theorems 2.11 and 2.12)

Orbit counts and asymptotics on `𝒪_n` from Section 2 of Higgins,
*Combinatorial results for semigroups of order-preserving mappings*:

- `card_orderPresFixEnd`, `card_orderPres_numOrbits`:
  `#{f ∈ 𝒪_n | numOrbits f = k} = catalanConv (2 * k) (n - k)` for `1 ≤ k ≤ n`.
- `card_indecomposable_orderPres`, `theorem_2_12`:
  The probability that a random member of `𝒪_n` is indecomposable is `2 / (n + 1)`.
- `sum_numOrbits_orderPres`, `theorem_2_11_mean`, `theorem_2_11_asymptotic`:
  `E(Z_n) = 4^{n-1} / C(2n-1, n-1)` and `E(Z_n) - √(nπ)/2 → 0` as `n → ∞`.
-/

public section

namespace Papers.arxiv_2611_15369

open Finset Real

/-! ### Orbit counts on `𝒪_n` via Catalan convolutions -/

private lemma last_lt_fix {m k : ℕ} (f : Fin m → Fin m) (hfix : #{i : Fin m | f i = i} = k + 1)
    (hm : 0 < m) (_hfend : f ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ =
      ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) (hk : 1 ≤ k) :
    ∃ q : Fin m, q.1 < m - 1 ∧ f q = q ∧
      ∀ j : Fin m, q.1 < j.1 → j.1 < m - 1 → f j ≠ j := by
  classical
  let S := (univ.filter fun j : Fin m ↦ j.1 < m - 1 ∧ f j = j)
  have hS_ne : S.Nonempty := by
    by_contra h_empty
    rw [not_nonempty_iff_eq_empty] at h_empty
    have hsub : (univ.filter fun j : Fin m ↦ f j = j) ⊆
        {⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩} := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj
      simp only [mem_singleton]
      by_contra hne
      have hlt : j.1 < m - 1 := by
        have := j.isLt
        rcases eq_or_lt_of_le (by omega : j.1 ≤ m - 1) with heq | hlt
        · exact absurd (Fin.ext heq) hne
        · exact hlt
      have hmem : j ∈ S := mem_filter.mpr ⟨mem_univ _, hlt, hj⟩
      rw [h_empty] at hmem
      exact notMem_empty j hmem
    have hle := card_le_card hsub
    rw [hfix, card_singleton] at hle
    omega
  let q₀ := S.max' hS_ne
  obtain ⟨_, hq₀_lt, hq₀_fix⟩ := mem_filter.mp (max'_mem S hS_ne)
  refine ⟨q₀, hq₀_lt, hq₀_fix, fun j hj1 hj2 heq ↦ ?_⟩
  have hj_mem : j ∈ S := mem_filter.mpr ⟨mem_univ _, hj2, heq⟩
  have hle := le_max' S j hj_mem
  have hle' : j.1 ≤ q₀.1 := hle
  omega

theorem card_orderPresFixEnd (m k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
    #(orderPresFixEnd m k) = catalanConv (2 * k - 1) (m - k) := by
  induction k generalizing m with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hkm
      simpa [catalanConv_one] using card_orderPresFixEnd_one p
    · classical
      have hm_pos : 0 < m := by omega
      have ih_eq : ∀ q ∈ Ico (k - 1) (m - 1),
          #(orderPresFixEnd (q + 1) k) = catalanConv (2 * k - 1) (q + 1 - k) :=
        fun q hq ↦ ih (q + 1) hk_pos (by rw [mem_Ico] at hq; omega)
      have hconv : catalanConv (2 * (k + 1) - 1) (m - (k + 1)) =
          ∑ q ∈ Ico (k - 1) (m - 1), #(orderPresFixEnd (q + 1) k) * catalan (m - 1 - q) := by
        have hadd := catalanConv_add (2 * k - 1) 2 (m - (k + 1))
        rw [show 2 * k - 1 + 2 = 2 * (k + 1) - 1 by omega] at hadd
        rw [hadd]
        have hshift : ∑ i ∈ range (m - k),
            catalanConv (2 * k - 1) i * catalanConv 2 (m - (k + 1) - i) =
            ∑ q ∈ Ico (k - 1) (m - 1),
              catalanConv (2 * k - 1) (q + 1 - k) * catalan (m - 1 - q) := by
          have hIco := Finset.sum_Ico_add' (fun q ↦ catalanConv (2 * k - 1) (q + 1 - k) *
            catalan (m - 1 - q)) 0 (m - k) (k - 1)
          rw [show 0 + (k - 1) = k - 1 by omega, show m - k + (k - 1) = m - 1 by omega,
            ← Finset.range_eq_Ico] at hIco
          rw [← hIco]
          refine sum_congr rfl fun i hi ↦ ?_
          rw [mem_range] at hi
          have hc2 : catalanConv 2 (m - (k + 1) - i) = catalan (m - 1 - (i + (k - 1))) := by
            have h11 := catalanConv_add 1 1 (m - (k + 1) - i)
            simp only [catalanConv_one] at h11
            rw [h11,
              ← Fin.sum_univ_eq_sum_range (fun a ↦ catalan a * catalan (m - (k + 1) - i - a)),
              ← catalan_succ]
            congr 1; omega
          rw [hc2, show i + (k - 1) + 1 - k = i by omega]
        rw [show m - (k + 1) + 1 = m - k by omega, hshift]
        refine sum_congr rfl fun q hq ↦ ?_
        rw [ih_eq q hq]
      rw [hconv]
      let secondLast : (Fin m → Fin m) → ℕ := fun f ↦
        if h : (univ.filter fun j : Fin m ↦ j.1 < m - 1 ∧ f j = j).Nonempty
        then ((univ.filter fun j : Fin m ↦ j.1 < m - 1 ∧ f j = j).max' h).1
        else m
      have hfib : ∀ f ∈ orderPresFixEnd m (k + 1), secondLast f ∈ Ico (k - 1) (m - 1) := by
        intro f hf
        simp only [mem_orderPresFixEnd] at hf
        obtain ⟨q₀, hq_lt, hq_fix, hq_no⟩ := last_lt_fix f hf.2.2 hm_pos (hf.2.1 hm_pos) hk_pos
        let q := q₀.1
        have hne : (univ.filter fun j : Fin m ↦ j.1 < m - 1 ∧ f j = j).Nonempty :=
          ⟨q₀, mem_filter.mpr ⟨mem_univ _, hq_lt, hq_fix⟩⟩
        have hq_eq : secondLast f = q := by
          dsimp only [secondLast]
          simp only [hne, ↓reduceDIte]
          have hmem := mem_filter.mp (max'_mem _ hne)
          have hle1 : q ≤ ((univ.filter fun j : Fin m ↦ j.1 < m - 1 ∧ f j = j).max' hne).1 :=
            le_max' _ q₀ (mem_filter.mpr ⟨mem_univ _, hq_lt, hq_fix⟩)
          have hle2 : ((univ.filter fun j : Fin m ↦ j.1 < m - 1 ∧ f j = j).max' hne).1 ≤ q := by
            by_contra hgt
            exact absurd hmem.2.2 (hq_no _ (not_le.mp hgt) hmem.2.1)
          omega
        rw [hq_eq, mem_Ico]
        refine ⟨?_, hq_lt⟩
        have hsub : (univ.filter fun j : Fin m ↦ f j = j) ⊆
            insert ⟨m - 1, Nat.sub_lt hm_pos Nat.zero_lt_one⟩
              (univ.filter fun j : Fin m ↦ j.1 < q + 1) := by
          intro j hj
          simp only [mem_filter, mem_univ, true_and] at hj
          simp only [mem_insert, mem_filter, mem_univ, true_and]
          by_cases hjm : j.1 = m - 1
          · left; exact Fin.ext hjm
          · right
            have hj_lt : j.1 < m - 1 := by have := j.isLt; omega
            by_contra hgt
            exact absurd hj (hq_no j (by omega) hj_lt)
        have hle := (card_le_card hsub).trans (card_insert_le _ _)
        have hcard_lt : #(univ.filter fun j : Fin m ↦ j.1 < q + 1) ≤ q + 1 := by
          have := card_le_card (s := univ.filter fun j : Fin m ↦ j.1 < q + 1)
            (t := univ) (subset_univ _)
          by_cases hqm : q + 1 ≤ m
          · rw [card_filter_lt_fin m (q + 1) hqm]
          · rw [card_fin] at this; omega
        rw [hf.2.2] at hle
        omega
      rw [card_eq_sum_card_fiberwise hfib]
      refine sum_congr rfl fun q hq ↦ ?_
      rw [mem_Ico] at hq
      have hgap := card_gap_no_fixed (m - 2 - q)
      rw [show m - 2 - q + 1 = m - 1 - q by omega] at hgap
      rw [← hgap, ← card_product]
      refine card_nbij'
        (fun f ↦
          ⟨fun i ↦ if hlt : (f ⟨i.1, by omega⟩).1 < q + 1
              then ⟨(f ⟨i.1, by omega⟩).1, hlt⟩ else ⟨q, by omega⟩,
           fun i ↦ if hlt : (f ⟨q + 1 + i.1, by omega⟩).1 - q < m - 2 - q + 2
              then ⟨(f ⟨q + 1 + i.1, by omega⟩).1 - q, hlt⟩ else ⟨0, by omega⟩⟩)
        (fun p i ↦
          if h1 : i.1 < q + 1 then ⟨(p.1 ⟨i.1, h1⟩).1, by have := (p.1 ⟨i.1, h1⟩).isLt; omega⟩
          else if h2 : i.1 < m - 1 then
            ⟨q + (p.2 ⟨i.1 - (q + 1), by omega⟩).1, by
              have := (p.2 ⟨i.1 - (q + 1), by omega⟩).isLt; omega⟩
          else ⟨m - 1, Nat.sub_lt hm_pos Nat.zero_lt_one⟩)
        (fun f hf ↦ ?_) (fun p hp ↦ ?_) (fun f hf ↦ ?_) (fun p hp ↦ ?_)
      · simp only [mem_coe, mem_filter, mem_orderPresFixEnd] at hf
        obtain ⟨⟨hf_mono, hfix, hcard_fix⟩, hq_eq⟩ := hf
        have hne : (univ.filter fun j : Fin m ↦ j.1 < m - 1 ∧ f j = j).Nonempty := by
          by_contra h_emp
          dsimp only [secondLast] at hq_eq
          rw [dite_eq_right (fun h ↦ absurd h h_emp)] at hq_eq
          omega
        have hq_max : ((univ.filter fun j : Fin m ↦ j.1 < m - 1 ∧ f j = j).max' hne).1 = q := by
          dsimp only [secondLast] at hq_eq
          simp only [hne, ↓reduceDIte] at hq_eq
          exact hq_eq
        have hq_mem := mem_filter.mp (max'_mem _ hne)
        have hq_fix : f ⟨q, by omega⟩ = ⟨q, by omega⟩ := by
          have hcongr : (univ.filter fun j : Fin m ↦ j.1 < m - 1 ∧ f j = j).max' hne =
              ⟨q, by omega⟩ := Fin.ext hq_max
          rw [← hcongr]; exact hq_mem.2.2
        have hq_no : ∀ j : Fin m, q < j.1 → j.1 < m - 1 → f j ≠ j := fun j hj1 hj2 heq ↦ by
          have hj_mem : j ∈ univ.filter fun x : Fin m ↦ x.1 < m - 1 ∧ f x = x :=
            mem_filter.mpr ⟨mem_univ _, hj2, heq⟩
          have hle := le_max' _ j hj_mem
          have hle' : j.1 ≤ ((univ.filter fun x : Fin m ↦ x.1 < m - 1 ∧ f x = x).max' hne).1 := hle
          omega
        have hle_q : ∀ i : Fin (q + 1), (f ⟨i.1, by omega⟩).1 < q + 1 := fun i ↦ by
          have hmono := hf_mono (Fin.mk_le_mk.mpr (by omega) :
            (⟨i.1, by omega⟩ : Fin m) ≤ ⟨q, by omega⟩)
          rw [hq_fix] at hmono
          have hmono' : (f ⟨i.1, by omega⟩).1 ≤ (⟨q, by omega⟩ : Fin m).1 := hmono
          dsimp only at hmono'
          omega
        have hgap_lt : ∀ i : Fin (m - 2 - q),
            (f ⟨q + 1 + i.1, by omega⟩).1 - q < m - 2 - q + 2 := fun i ↦ by
          have hmono := hf_mono (Fin.mk_le_mk.mpr (by omega) :
            (⟨q + 1 + i.1, by omega⟩ : Fin m) ≤ ⟨m - 1, Nat.sub_lt hm_pos Nat.zero_lt_one⟩)
          rw [hfix hm_pos] at hmono
          have hmono' : (f ⟨q + 1 + i.1, by omega⟩).1 ≤
              (⟨m - 1, Nat.sub_lt hm_pos Nat.zero_lt_one⟩ : Fin m).1 := hmono
          dsimp only at hmono'
          omega
        simp only [mem_coe, mem_product, mem_orderPresFixEnd, mem_filter, mem_univ,
          true_and]
        refine ⟨⟨fun i1 i2 hi ↦ ?_, fun _ ↦ ?_, ?_⟩, ⟨fun i1 i2 hi ↦ ?_, fun i ↦ ?_⟩⟩
        · simp only [hle_q i1, hle_q i2]
          exact Fin.mk_le_mk.mpr (hf_mono (Fin.mk_le_mk.mpr hi))
        · simp only [Nat.add_sub_cancel, hle_q ⟨q, Nat.lt_succ_self q⟩, ↓reduceDIte]
          ext; dsimp only
          exact congr_arg Fin.val hq_fix
        · let emb : Fin (q + 1) ↪ Fin m :=
            ⟨fun i ↦ ⟨i.1, by omega⟩, fun x y h ↦ Fin.ext (by
              have := congr_arg Fin.val h; dsimp only at this; exact this)⟩
          have hsub_eq : (univ.filter fun i : Fin (q + 1) ↦
              (if hlt : (f ⟨i.1, by omega⟩).1 < q + 1 then ⟨(f ⟨i.1, by omega⟩).1, hlt⟩
               else ⟨q, by omega⟩) = i).map emb =
              (univ.filter fun j : Fin m ↦ f j = j) \
                {⟨m - 1, Nat.sub_lt hm_pos Nat.zero_lt_one⟩} := by
            ext j
            simp only [mem_map, mem_filter, mem_univ, true_and, mem_sdiff, mem_singleton, emb]
            constructor
            · rintro ⟨i, hi, rfl⟩
              simp only [hle_q i, ↓reduceDIte, Fin.ext_iff] at hi
              refine ⟨Fin.ext hi, fun heq ↦ ?_⟩
              have : i.1 = m - 1 := congr_arg Fin.val heq
              omega
            · rintro ⟨hj_fix, hj_ne⟩
              have hj_lt : j.1 < m - 1 := by
                have := j.isLt
                rcases eq_or_lt_of_le (by omega : j.1 ≤ m - 1) with h | h
                · exact absurd (Fin.ext h) hj_ne
                · exact h
              have hj_le : j.1 < q + 1 := by
                by_contra hgt
                exact absurd hj_fix (hq_no j (by omega) hj_lt)
              refine ⟨⟨j.1, hj_le⟩, ?_, Fin.ext rfl⟩
              simp only [hle_q ⟨j.1, hj_le⟩, ↓reduceDIte]
              have hcongr : (⟨j.1, by omega⟩ : Fin m) = j := Fin.ext rfl
              ext; dsimp only; rw [hcongr]; exact congr_arg Fin.val hj_fix
          have hcard_sdiff : #((univ.filter fun j : Fin m ↦ f j = j) \
              {⟨m - 1, Nat.sub_lt hm_pos Nat.zero_lt_one⟩}) = k := by
            have hmem_end : ⟨m - 1, Nat.sub_lt hm_pos Nat.zero_lt_one⟩ ∈
                univ.filter fun j : Fin m ↦ f j = j := by
              simp only [mem_filter, mem_univ, true_and]; exact hfix hm_pos
            rw [card_sdiff_of_subset (singleton_subset_iff.mpr hmem_end),
              hcard_fix, card_singleton]
            omega
          have hcm : #((univ.filter fun i : Fin (q + 1) ↦
              (if hlt : (f ⟨i.1, by omega⟩).1 < q + 1 then ⟨(f ⟨i.1, by omega⟩).1, hlt⟩
               else ⟨q, by omega⟩) = i).map emb) =
              #(univ.filter fun i : Fin (q + 1) ↦
                (if hlt : (f ⟨i.1, by omega⟩).1 < q + 1 then ⟨(f ⟨i.1, by omega⟩).1, hlt⟩
                 else ⟨q, by omega⟩) = i) := card_map emb
          rw [hsub_eq, hcard_sdiff] at hcm
          exact hcm.symm
        · simp only [hgap_lt i1, hgap_lt i2, ↓reduceDIte]
          exact Fin.mk_le_mk.mpr (Nat.sub_le_sub_right (hf_mono (Fin.mk_le_mk.mpr (by omega))) _)
        · simp only [hgap_lt i, ↓reduceDIte]
          have hge_q : q ≤ (f ⟨q + 1 + i.1, by omega⟩).1 := by
            have := hf_mono (Fin.mk_le_mk.mpr (by omega) :
              (⟨q, by omega⟩ : Fin m) ≤ ⟨q + 1 + i.1, by omega⟩)
            rw [hq_fix] at this
            have this' : (⟨q, by omega⟩ : Fin m).1 ≤ (f ⟨q + 1 + i.1, by omega⟩).1 := this
            dsimp only at this'
            exact this'
          have hne' := hq_no ⟨q + 1 + i.1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
          have hne_val : (f ⟨q + 1 + i.1, by omega⟩).1 ≠ q + 1 + i.1 := fun h ↦ hne' (Fin.ext h)
          omega
      · simp only [mem_coe, mem_product, mem_orderPresFixEnd, mem_filter, mem_univ,
          true_and] at hp
        obtain ⟨⟨hu_mono, hu_fix, hu_card⟩, ⟨hg_mono, hg_ne⟩⟩ := hp
        simp only [mem_coe, mem_filter, mem_orderPresFixEnd]
        have hu_end : (p.1 ⟨q, Nat.lt_succ_self q⟩).1 = q := by
          have := hu_fix (Nat.succ_pos q)
          simp only [Nat.add_sub_cancel] at this
          exact congr_arg Fin.val this
        have hmono : Monotone (fun i : Fin m ↦
            if h1 : i.1 < q + 1 then
              (⟨(p.1 ⟨i.1, h1⟩).1, by have := (p.1 ⟨i.1, h1⟩).isLt; omega⟩ : Fin m)
            else if h2 : i.1 < m - 1 then
              (⟨q + (p.2 ⟨i.1 - (q + 1), by omega⟩).1, by
                have := (p.2 ⟨i.1 - (q + 1), by omega⟩).isLt; omega⟩ : Fin m)
            else (⟨m - 1, Nat.sub_lt hm_pos Nat.zero_lt_one⟩ : Fin m)) := by
          intro i1 i2 hi
          dsimp only
          split_ifs
          · exact Fin.mk_le_mk.mpr (hu_mono (Fin.mk_le_mk.mpr hi))
          · have hu1 := (p.1 ⟨i1.1, by assumption⟩).isLt
            exact Fin.mk_le_mk.mpr (by omega)
          · have hu1 := (p.1 ⟨i1.1, by assumption⟩).isLt
            exact Fin.mk_le_mk.mpr (by omega)
          · omega
          · exact Fin.mk_le_mk.mpr (by
              have : (p.2 ⟨i1.1 - (q + 1), by omega⟩).1 ≤ (p.2 ⟨i2.1 - (q + 1), by omega⟩).1 :=
                hg_mono (Fin.mk_le_mk.mpr (by omega))
              omega)
          · have hg1 := (p.2 ⟨i1.1 - (q + 1), by omega⟩).isLt
            exact Fin.mk_le_mk.mpr (by omega)
          · omega
          · omega
          · exact le_rfl
        have hfix_end : ∀ h : 0 < m, (fun i : Fin m ↦
            if h1 : i.1 < q + 1 then
              (⟨(p.1 ⟨i.1, h1⟩).1, by have := (p.1 ⟨i.1, h1⟩).isLt; omega⟩ : Fin m)
            else if h2 : i.1 < m - 1 then
              (⟨q + (p.2 ⟨i.1 - (q + 1), by omega⟩).1, by
                have := (p.2 ⟨i.1 - (q + 1), by omega⟩).isLt; omega⟩ : Fin m)
            else (⟨m - 1, Nat.sub_lt hm_pos Nat.zero_lt_one⟩ : Fin m))
            ⟨m - 1, Nat.sub_lt h Nat.zero_lt_one⟩ =
            ⟨m - 1, Nat.sub_lt h Nat.zero_lt_one⟩ := fun _ ↦ by
          dsimp only
          have h1 : ¬ m - 1 < q + 1 := by omega
          have h2 : ¬ m - 1 < m - 1 := lt_irrefl _
          simp only [h1, h2, ↓reduceDIte]
        let emb : Fin (q + 1) ↪ Fin m :=
          ⟨fun i ↦ ⟨i.1, by omega⟩, fun x y h ↦ Fin.ext (by
            have := congr_arg Fin.val h; dsimp only at this; exact this)⟩
        have hfix_set : (univ.filter fun i : Fin m ↦ (if h1 : i.1 < q + 1 then
            ⟨(p.1 ⟨i.1, h1⟩).1, by have := (p.1 ⟨i.1, h1⟩).isLt; omega⟩
            else if h2 : i.1 < m - 1 then
              ⟨q + (p.2 ⟨i.1 - (q + 1), by omega⟩).1, by
                have := (p.2 ⟨i.1 - (q + 1), by omega⟩).isLt; omega⟩
            else ⟨m - 1, Nat.sub_lt hm_pos Nat.zero_lt_one⟩) = i) =
            insert ⟨m - 1, Nat.sub_lt hm_pos Nat.zero_lt_one⟩
              ((univ.filter fun i : Fin (q + 1) ↦ p.1 i = i).map emb) := by
          ext i
          simp only [mem_filter, mem_univ, true_and, mem_insert, mem_map, emb]
          split_ifs with h1 h2
          · constructor
            · intro heq
              right
              refine ⟨⟨i.1, h1⟩, ?_, Fin.ext rfl⟩
              exact Fin.ext (by simpa using congr_arg Fin.val heq)
            · rintro (heq | ⟨j, hj, rfl⟩)
              · have : i.1 = m - 1 := congr_arg Fin.val heq; omega
              · have hcongr : (⟨(emb j).1, h1⟩ : Fin (q + 1)) = j := Fin.ext rfl
                exact Fin.ext (by dsimp only; rw [hcongr]; exact congr_arg Fin.val hj)
          · constructor
            · intro heq
              have hg_eq := hg_ne ⟨i.1 - (q + 1), by omega⟩
              have hval : q + (p.2 ⟨i.1 - (q + 1), by omega⟩).1 = i.1 := congr_arg Fin.val heq
              dsimp only at hg_eq; omega
            · rintro (heq | ⟨j, _, rfl⟩)
              · have : i.1 = m - 1 := congr_arg Fin.val heq; omega
              · have hemb : (emb j).1 = j.1 := rfl
                rw [hemb] at h1; have := j.isLt; omega
          · constructor
            · intro _; left; ext; dsimp only; omega
            · rintro (heq | ⟨j, _, rfl⟩)
              · exact heq.symm
              · have hemb : (emb j).1 = j.1 := rfl
                rw [hemb] at h1; have := j.isLt; omega
        have hnot_mem : ⟨m - 1, Nat.sub_lt hm_pos Nat.zero_lt_one⟩ ∉
            (univ.filter fun i : Fin (q + 1) ↦ p.1 i = i).map emb := by
          simp only [mem_map, mem_filter, mem_univ, true_and, emb]
          rintro ⟨j, _, heq⟩
          have : j.1 = m - 1 := congr_arg Fin.val heq
          have := j.isLt; omega
        have hcard_eq : #(univ.filter fun i : Fin m ↦ (if h1 : i.1 < q + 1 then
            (⟨(p.1 ⟨i.1, h1⟩).1, by have := (p.1 ⟨i.1, h1⟩).isLt; omega⟩ : Fin m)
            else if h2 : i.1 < m - 1 then
              (⟨q + (p.2 ⟨i.1 - (q + 1), by omega⟩).1, by
                have := (p.2 ⟨i.1 - (q + 1), by omega⟩).isLt; omega⟩ : Fin m)
            else ⟨m - 1, Nat.sub_lt hm_pos Nat.zero_lt_one⟩) = i) = k + 1 := by
          rw [hfix_set, card_insert_of_notMem hnot_mem, card_map, hu_card]
        have hsecond : secondLast (fun i : Fin m ↦
            if h1 : i.1 < q + 1 then
              (⟨(p.1 ⟨i.1, h1⟩).1, by have := (p.1 ⟨i.1, h1⟩).isLt; omega⟩ : Fin m)
            else if h2 : i.1 < m - 1 then
              (⟨q + (p.2 ⟨i.1 - (q + 1), by omega⟩).1, by
                have := (p.2 ⟨i.1 - (q + 1), by omega⟩).isLt; omega⟩ : Fin m)
            else ⟨m - 1, Nat.sub_lt hm_pos Nat.zero_lt_one⟩) = q := by
          have hne_set : (univ.filter fun j : Fin m ↦ j.1 < m - 1 ∧ (if h1 : j.1 < q + 1 then
              ⟨(p.1 ⟨j.1, h1⟩).1, by have := (p.1 ⟨j.1, h1⟩).isLt; omega⟩
              else if h2 : j.1 < m - 1 then
                ⟨q + (p.2 ⟨j.1 - (q + 1), by omega⟩).1, by
                  have := (p.2 ⟨j.1 - (q + 1), by omega⟩).isLt; omega⟩
              else ⟨m - 1, Nat.sub_lt hm_pos Nat.zero_lt_one⟩) = j).Nonempty := by
            refine ⟨⟨q, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, ?_⟩⟩
            have h1 : q < q + 1 := Nat.lt_succ_self q
            simp only [h1, ↓reduceDIte]
            ext; dsimp only; exact hu_end
          dsimp only [secondLast]
          simp only [hne_set, ↓reduceDIte]
          refine le_antisymm ?_ ?_
          · refine Finset.max'_le _ hne_set (⟨q, by omega⟩ : Fin m) fun j hj ↦ ?_
            simp only [mem_filter, mem_univ, true_and] at hj
            split_ifs at hj with h1 h2
            · change j.1 ≤ (⟨q, by omega⟩ : Fin m).1; dsimp only; omega
            · have hg_eq := hg_ne ⟨j.1 - (q + 1), by omega⟩
              have hval : q + (p.2 ⟨j.1 - (q + 1), by omega⟩).1 = j.1 := congr_arg Fin.val hj.2
              dsimp only at hg_eq; omega
            · change j.1 ≤ (⟨q, by omega⟩ : Fin m).1; dsimp only; omega
          · exact le_max' _ (⟨q, by omega⟩ : Fin m)
              (mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, by
                have h1 : q < q + 1 := Nat.lt_succ_self q
                simp only [h1, ↓reduceDIte]; ext; dsimp only; exact hu_end⟩)
        exact ⟨⟨hmono, hfix_end, hcard_eq⟩, hsecond⟩
      · simp only [mem_coe, mem_filter, mem_orderPresFixEnd] at hf
        obtain ⟨⟨hf_mono, hfix, _⟩, hq_eq⟩ := hf
        have hne : (univ.filter fun j : Fin m ↦ j.1 < m - 1 ∧ f j = j).Nonempty := by
          by_contra h_emp
          dsimp only [secondLast] at hq_eq
          rw [dite_eq_right (fun h ↦ absurd h h_emp)] at hq_eq
          omega
        have hq_max : ((univ.filter fun j : Fin m ↦ j.1 < m - 1 ∧ f j = j).max' hne).1 = q := by
          dsimp only [secondLast] at hq_eq
          simp only [hne, ↓reduceDIte] at hq_eq
          exact hq_eq
        have hq_mem := mem_filter.mp (max'_mem _ hne)
        have hq_fix : f ⟨q, by omega⟩ = ⟨q, by omega⟩ := by
          have hcongr : (univ.filter fun j : Fin m ↦ j.1 < m - 1 ∧ f j = j).max' hne =
              ⟨q, by omega⟩ := Fin.ext hq_max
          rw [← hcongr]; exact hq_mem.2.2
        have hle_q : ∀ i : Fin (q + 1), (f ⟨i.1, by omega⟩).1 < q + 1 := fun i ↦ by
          have hmono := hf_mono (Fin.mk_le_mk.mpr (by omega) :
            (⟨i.1, by omega⟩ : Fin m) ≤ ⟨q, by omega⟩)
          rw [hq_fix] at hmono
          have hmono' : (f ⟨i.1, by omega⟩).1 ≤ (⟨q, by omega⟩ : Fin m).1 := hmono
          dsimp only at hmono'
          omega
        have hgap_lt : ∀ i : Fin (m - 2 - q),
            (f ⟨q + 1 + i.1, by omega⟩).1 - q < m - 2 - q + 2 := fun i ↦ by
          have hmono := hf_mono (Fin.mk_le_mk.mpr (by omega) :
            (⟨q + 1 + i.1, by omega⟩ : Fin m) ≤ ⟨m - 1, Nat.sub_lt hm_pos Nat.zero_lt_one⟩)
          rw [hfix hm_pos] at hmono
          have hmono' : (f ⟨q + 1 + i.1, by omega⟩).1 ≤
              (⟨m - 1, Nat.sub_lt hm_pos Nat.zero_lt_one⟩ : Fin m).1 := hmono
          dsimp only at hmono'
          omega
        ext i
        dsimp only
        by_cases h1 : i.1 < q + 1
        · have hlt := hle_q ⟨i.1, h1⟩
          simp only [h1, ↓reduceDIte, hlt]
        · by_cases h2 : i.1 < m - 1
          · have hlt := hgap_lt ⟨i.1 - (q + 1), by omega⟩
            simp only [h1, h2, ↓reduceDIte, hlt]
            have hge_q : q ≤ (f ⟨q + 1 + (i.1 - (q + 1)), by omega⟩).1 := by
              have := hf_mono (Fin.mk_le_mk.mpr (by omega) :
                (⟨q, by omega⟩ : Fin m) ≤ ⟨q + 1 + (i.1 - (q + 1)), by omega⟩)
              rw [hq_fix] at this
              have this' : (⟨q, by omega⟩ : Fin m).1 ≤
                  (f ⟨q + 1 + (i.1 - (q + 1)), by omega⟩).1 := this
              dsimp only at this'
              exact this'
            have hcongr2 : (⟨q + 1 + (i.1 - (q + 1)), by omega⟩ : Fin m) = i :=
              Fin.ext (by dsimp only; omega)
            rw [hcongr2] at hge_q
            rw [hcongr2]
            omega
          · simp only [h1, h2, ↓reduceDIte]
            have hi : i = ⟨m - 1, Nat.sub_lt hm_pos Nat.zero_lt_one⟩ :=
              Fin.ext (by have := i.isLt; dsimp only; omega)
            have hfix' := hfix hm_pos
            rw [hi, hfix']
      · simp only [mem_coe, mem_product, mem_orderPresFixEnd, mem_filter, mem_univ,
          true_and] at hp
        obtain ⟨⟨hu_mono, _, _⟩, ⟨hg_mono, _⟩⟩ := hp
        ext1
        · ext i
          dsimp only
          have h1 : i.1 < q + 1 := i.isLt
          have hlt' : (p.1 ⟨i.1, h1⟩).1 < q + 1 := (p.1 ⟨i.1, h1⟩).isLt
          simp only [h1, ↓reduceDIte, hlt']
        · ext i
          dsimp only
          have h1 : ¬ q + 1 + i.1 < q + 1 := by omega
          have h2 : q + 1 + i.1 < m - 1 := by omega
          have hlt' : q + (p.2 ⟨q + 1 + i.1 - (q + 1), by omega⟩).1 - q < m - 2 - q + 2 := by
            have := (p.2 ⟨q + 1 + i.1 - (q + 1), by omega⟩).isLt; omega
          simp only [h1, h2, ↓reduceDIte, hlt']
          have hcongr : (⟨q + 1 + i.1 - (q + 1), by omega⟩ : Fin (m - 2 - q)) = i :=
            Fin.ext (by dsimp only; omega)
          rw [hcongr]
          omega

private lemma last_fix_orderPres {n : ℕ} (f : Fin n → Fin n) (hf : Monotone f) (hn : 0 < n) :
    ∃ p : Fin n, f p = p ∧ ∀ j : Fin n, p < j → f j ≠ j := by
  classical
  let S := univ.filter fun j : Fin n ↦ f j = j
  have hS_ne : S.Nonempty := by
    by_contra h_emp
    rw [not_nonempty_iff_eq_empty] at h_emp
    have h0_ne : f ⟨0, hn⟩ ≠ ⟨0, hn⟩ := fun heq ↦ by
      have h0 : (⟨0, hn⟩ : Fin n) ∈ S := mem_filter.mpr ⟨mem_univ _, heq⟩
      rw [h_emp] at h0; exact notMem_empty _ h0
    have hmax : ∀ m : ℕ, ∀ hm : m < n, m < (f ⟨m, hm⟩).1 := by
      intro m
      induction m with
      | zero =>
        intro hm
        have h0_pos : (f ⟨0, hn⟩).1 ≠ 0 := fun h ↦ h0_ne (Fin.ext h)
        omega
      | succ m ih =>
        intro hm
        have hm_lt : m < n := by omega
        have h1 := ih hm_lt
        have h2 : (f ⟨m, hm_lt⟩).1 ≤ (f ⟨m + 1, hm⟩).1 := hf (Fin.mk_le_mk.mpr (by omega))
        have hne : f ⟨m + 1, hm⟩ ≠ ⟨m + 1, hm⟩ := fun heq ↦ by
          have hmem : (⟨m + 1, hm⟩ : Fin n) ∈ S := mem_filter.mpr ⟨mem_univ _, heq⟩
          rw [h_emp] at hmem; exact notMem_empty _ hmem
        have hne' : (f ⟨m + 1, hm⟩).1 ≠ m + 1 := fun h ↦ hne (Fin.ext h)
        omega
    have := hmax (n - 1) (Nat.sub_lt hn Nat.zero_lt_one)
    have hlt := (f ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩).isLt
    omega
  let p := S.max' hS_ne
  have hp_mem := mem_filter.mp (max'_mem S hS_ne)
  refine ⟨p, hp_mem.2, fun j hj heq ↦ ?_⟩
  have hj_mem : j ∈ S := mem_filter.mpr ⟨mem_univ _, heq⟩
  have hle := le_max' S j hj_mem
  have hle' : j.1 ≤ p.1 := hle
  have hj' : p.1 < j.1 := hj
  omega

theorem card_orderPres_numOrbits (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    #{f ∈ orderPres n | numOrbits f = k} = catalanConv (2 * k) (n - k) := by
  classical
  have hn_pos : 0 < n := by omega
  have hconv : catalanConv (2 * k) (n - k) =
      ∑ p ∈ Ico (k - 1) n, #(orderPresFixEnd (p + 1) k) * catalan (n - 1 - p) := by
    have hadd := catalanConv_add (2 * k - 1) 1 (n - k)
    rw [show 2 * k - 1 + 1 = 2 * k by omega] at hadd
    rw [hadd]
    have hIco := Finset.sum_Ico_add' (fun p ↦ catalanConv (2 * k - 1) (p + 1 - k) *
      catalan (n - 1 - p)) 0 (n - k + 1) (k - 1)
    rw [show 0 + (k - 1) = k - 1 by omega, show n - k + 1 + (k - 1) = n by omega,
      ← Finset.range_eq_Ico] at hIco
    have hshift : ∑ i ∈ range (n - k + 1),
        catalanConv (2 * k - 1) i * catalanConv 1 (n - k - i) =
        ∑ p ∈ Ico (k - 1) n, #(orderPresFixEnd (p + 1) k) * catalan (n - 1 - p) := by
      have h1 : ∑ i ∈ range (n - k + 1),
          catalanConv (2 * k - 1) i * catalanConv 1 (n - k - i) =
          ∑ p ∈ Ico (k - 1) n, catalanConv (2 * k - 1) (p + 1 - k) * catalan (n - 1 - p) := by
        refine (sum_congr rfl fun i hi ↦ ?_).trans hIco
        rw [mem_range] at hi
        rw [show i + (k - 1) + 1 - k = i by omega, catalanConv_one,
          show n - 1 - (i + (k - 1)) = n - k - i by omega]
      rw [h1]
      refine sum_congr rfl fun p hp ↦ ?_
      rw [mem_Ico] at hp
      rw [card_orderPresFixEnd (p + 1) k hk (by omega)]
    rw [hshift]
  rw [hconv]
  have h_eq : {f ∈ orderPres n | numOrbits f = k} =
      (orderPres n).filter fun f ↦ #{i : Fin n | f i = i} = k := by
    ext f; simp only [mem_filter, mem_orderPres]
    constructor
    · rintro ⟨hf, hk_eq⟩
      refine ⟨hf, ?_⟩
      rwa [← Fintype.card_subtype, ← numOrbits_eq_card_fixedPoints hf]
    · rintro ⟨hf, hk_eq⟩
      refine ⟨hf, ?_⟩
      rwa [numOrbits_eq_card_fixedPoints hf, Fintype.card_subtype]
  rw [h_eq]
  let lastFix : (Fin n → Fin n) → ℕ := fun f ↦
    if h : (univ.filter fun j : Fin n ↦ f j = j).Nonempty
    then ((univ.filter fun j : Fin n ↦ f j = j).max' h).1
    else n
  have hfib : ∀ f ∈ (orderPres n).filter (fun f ↦ #{i : Fin n | f i = i} = k),
      lastFix f ∈ Ico (k - 1) n := by
    intro f hf
    simp only [mem_filter, mem_orderPres] at hf
    obtain ⟨hf_mono, hcard_fix⟩ := hf
    obtain ⟨p₀, hp_fix, hp_no⟩ := last_fix_orderPres f hf_mono hn_pos
    have hne : (univ.filter fun j : Fin n ↦ f j = j).Nonempty :=
      ⟨p₀, mem_filter.mpr ⟨mem_univ _, hp_fix⟩⟩
    have hp_eq : lastFix f = p₀.1 := by
      dsimp only [lastFix]
      simp only [hne, ↓reduceDIte]
      have hmem := mem_filter.mp (max'_mem _ hne)
      have hle1 : p₀.1 ≤ ((univ.filter fun j : Fin n ↦ f j = j).max' hne).1 :=
        le_max' (univ.filter fun j : Fin n ↦ f j = j) p₀ (mem_filter.mpr ⟨mem_univ _, hp_fix⟩)
      have hle2 : ((univ.filter fun j : Fin n ↦ f j = j).max' hne).1 ≤ p₀.1 := by
        by_contra hgt
        exact absurd hmem.2 (hp_no _ (Fin.mk_lt_mk.mpr (not_le.mp hgt)))
      omega
    rw [hp_eq, mem_Ico]
    refine ⟨?_, p₀.isLt⟩
    have hsub : (univ.filter fun j : Fin n ↦ f j = j) ⊆
        univ.filter fun j : Fin n ↦ j.1 < p₀.1 + 1 := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      by_contra hgt
      exact absurd hj (hp_no j (Fin.mk_lt_mk.mpr (by omega)))
    have hle := card_le_card hsub
    rw [hcard_fix, card_filter_lt_fin n (p₀.1 + 1) p₀.isLt] at hle
    omega
  rw [card_eq_sum_card_fiberwise hfib]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [mem_Ico] at hp
  rw [← card_subDiag (n - 1 - p), ← card_product]
  refine card_nbij'
    (fun f ↦
      ⟨fun i ↦ if hlt : (f ⟨i.1, by omega⟩).1 < p + 1
          then ⟨(f ⟨i.1, by omega⟩).1, hlt⟩ else ⟨p, Nat.lt_succ_self p⟩,
       fun i ↦ if hlt : (f ⟨p + 1 + i.1, by omega⟩).1 - p < n - 1 - p + 1
          then ⟨(f ⟨p + 1 + i.1, by omega⟩).1 - p, hlt⟩ else ⟨0, by omega⟩⟩)
    (fun q i ↦
      if h1 : i.1 < p + 1 then (⟨(q.1 ⟨i.1, h1⟩).1, by have := (q.1 ⟨i.1, h1⟩).isLt; omega⟩ : Fin n)
      else (⟨p + (q.2 ⟨i.1 - (p + 1), by omega⟩).1, by
        have := (q.2 ⟨i.1 - (p + 1), by omega⟩).isLt; omega⟩ : Fin n))
    (fun f hf ↦ ?_) (fun q hq ↦ ?_) (fun f hf ↦ ?_) (fun q hq ↦ ?_)
  · simp only [mem_coe, mem_filter, mem_orderPres] at hf
    obtain ⟨⟨hf_mono, hcard_fix⟩, hp_eq⟩ := hf
    have hne : (univ.filter fun j : Fin n ↦ f j = j).Nonempty := by
      by_contra h_emp
      dsimp only [lastFix] at hp_eq
      rw [dite_eq_right (fun h ↦ absurd h h_emp)] at hp_eq
      omega
    have hp_max : ((univ.filter fun j : Fin n ↦ f j = j).max' hne).1 = p := by
      dsimp only [lastFix] at hp_eq
      simp only [hne, ↓reduceDIte] at hp_eq
      exact hp_eq
    have hp_mem := mem_filter.mp (max'_mem _ hne)
    have hp_fix : f ⟨p, hp.2⟩ = ⟨p, hp.2⟩ := by
      have hcongr : (univ.filter fun j : Fin n ↦ f j = j).max' hne = ⟨p, hp.2⟩ := Fin.ext hp_max
      rw [← hcongr]; exact hp_mem.2
    have hp_no : ∀ j : Fin n, p < j.1 → f j ≠ j := fun j hj heq ↦ by
      have hj_mem : j ∈ univ.filter fun x : Fin n ↦ f x = x := mem_filter.mpr ⟨mem_univ _, heq⟩
      have hle := le_max' _ j hj_mem
      have hle' : j.1 ≤ ((univ.filter fun x : Fin n ↦ f x = x).max' hne).1 := hle
      omega
    have hle_p : ∀ i : Fin (p + 1), (f ⟨i.1, by omega⟩).1 < p + 1 := fun i ↦ by
      have hmono := hf_mono (Fin.mk_le_mk.mpr (by omega) :
        (⟨i.1, by omega⟩ : Fin n) ≤ ⟨p, hp.2⟩)
      rw [hp_fix] at hmono
      have hmono' : (f ⟨i.1, by omega⟩).1 ≤ (⟨p, hp.2⟩ : Fin n).1 := hmono
      dsimp only at hmono'
      omega
    have hsub_lt : ∀ i : Fin (n - 1 - p),
        (f ⟨p + 1 + i.1, by omega⟩).1 - p < n - 1 - p + 1 := fun i ↦ by
      have := (f ⟨p + 1 + i.1, by omega⟩).isLt
      omega
    simp only [mem_coe, mem_product, mem_orderPresFixEnd, mem_subDiag]
    refine ⟨⟨fun i1 i2 hi ↦ ?_, fun _ ↦ ?_, ?_⟩, ⟨fun i1 i2 hi ↦ ?_, fun i ↦ ?_⟩⟩
    · simp only [hle_p i1, hle_p i2, ↓reduceDIte]
      exact Fin.mk_le_mk.mpr (hf_mono (Fin.mk_le_mk.mpr hi))
    · simp only [Nat.add_sub_cancel, hle_p ⟨p, Nat.lt_succ_self p⟩, ↓reduceDIte]
      exact Fin.ext (by dsimp only; exact congr_arg Fin.val hp_fix)
    · let emb : Fin (p + 1) ↪ Fin n :=
        ⟨fun i ↦ ⟨i.1, by omega⟩, fun x y h ↦ Fin.ext (by
          have := congr_arg Fin.val h; dsimp only at this; exact this)⟩
      have hsub_eq : (univ.filter fun i : Fin (p + 1) ↦
          (if hlt : (f ⟨i.1, by omega⟩).1 < p + 1 then ⟨(f ⟨i.1, by omega⟩).1, hlt⟩
           else ⟨p, Nat.lt_succ_self p⟩) = i).map emb =
          univ.filter fun j : Fin n ↦ f j = j := by
        ext j
        simp only [mem_map, mem_filter, mem_univ, true_and, emb]
        constructor
        · rintro ⟨i, hi, rfl⟩
          simp only [hle_p i, ↓reduceDIte, Fin.ext_iff] at hi
          exact Fin.ext hi
        · intro hj_fix
          have hj_le : j.1 < p + 1 := by
            by_contra hgt
            exact absurd hj_fix (hp_no j (by omega))
          refine ⟨⟨j.1, hj_le⟩, ?_, Fin.ext rfl⟩
          simp only [hle_p ⟨j.1, hj_le⟩, ↓reduceDIte]
          have hcongr : (⟨j.1, by omega⟩ : Fin n) = j := Fin.ext rfl
          exact Fin.ext (by dsimp only; rw [hcongr]; exact congr_arg Fin.val hj_fix)
      have hcm : #((univ.filter fun i : Fin (p + 1) ↦
          (if hlt : (f ⟨i.1, by omega⟩).1 < p + 1 then ⟨(f ⟨i.1, by omega⟩).1, hlt⟩
           else ⟨p, Nat.lt_succ_self p⟩) = i).map emb) =
          #(univ.filter fun i : Fin (p + 1) ↦
            (if hlt : (f ⟨i.1, by omega⟩).1 < p + 1 then ⟨(f ⟨i.1, by omega⟩).1, hlt⟩
             else ⟨p, Nat.lt_succ_self p⟩) = i) := card_map emb
      rw [hsub_eq, hcard_fix] at hcm
      exact hcm.symm
    · simp only [hsub_lt i1, hsub_lt i2, ↓reduceDIte]
      exact Fin.mk_le_mk.mpr (Nat.sub_le_sub_right (hf_mono (Fin.mk_le_mk.mpr (by omega))) _)
    · simp only [hsub_lt i, ↓reduceDIte]
      have hlt_j : (f ⟨p + 1 + i.1, by omega⟩).1 < p + 1 + i.1 :=
        no_fixed_gt_lt f hf_mono ⟨p, hp.2⟩ (fun j hj ↦ hp_no j hj)
          ⟨p + 1 + i.1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
      omega
  · simp only [mem_coe, mem_product, mem_orderPresFixEnd, mem_subDiag] at hq
    obtain ⟨⟨hu_mono, hu_fix, hu_card⟩, ⟨hv_mono, hv_sub⟩⟩ := hq
    simp only [mem_coe, mem_filter, mem_orderPres]
    have hu_end : (q.1 ⟨p, Nat.lt_succ_self p⟩).1 = p := by
      have := hu_fix (Nat.succ_pos p)
      simp only [Nat.add_sub_cancel] at this
      exact congr_arg Fin.val this
    have hmono : Monotone (fun i : Fin n ↦
        if h1 : i.1 < p + 1 then
          (⟨(q.1 ⟨i.1, h1⟩).1, by have := (q.1 ⟨i.1, h1⟩).isLt; omega⟩ : Fin n)
        else (⟨p + (q.2 ⟨i.1 - (p + 1), by omega⟩).1, by
          have := (q.2 ⟨i.1 - (p + 1), by omega⟩).isLt; omega⟩ : Fin n)) := by
      intro i1 i2 hi
      dsimp only
      split_ifs
      · exact Fin.mk_le_mk.mpr (hu_mono (Fin.mk_le_mk.mpr hi))
      · have hu1 := (q.1 ⟨i1.1, by assumption⟩).isLt
        exact Fin.mk_le_mk.mpr (by omega)
      · omega
      · exact Fin.mk_le_mk.mpr (by
          have : (q.2 ⟨i1.1 - (p + 1), by omega⟩).1 ≤ (q.2 ⟨i2.1 - (p + 1), by omega⟩).1 :=
            hv_mono _ _ (Fin.mk_le_mk.mpr (by omega))
          omega)
    let emb : Fin (p + 1) ↪ Fin n :=
      ⟨fun i ↦ ⟨i.1, by omega⟩, fun x y h ↦ Fin.ext (by
        have := congr_arg Fin.val h; dsimp only at this; exact this)⟩
    have hfix_set : (univ.filter fun i : Fin n ↦ (if h1 : i.1 < p + 1 then
        (⟨(q.1 ⟨i.1, h1⟩).1, by have := (q.1 ⟨i.1, h1⟩).isLt; omega⟩ : Fin n)
        else (⟨p + (q.2 ⟨i.1 - (p + 1), by omega⟩).1, by
          have := (q.2 ⟨i.1 - (p + 1), by omega⟩).isLt; omega⟩ : Fin n)) = i) =
        (univ.filter fun i : Fin (p + 1) ↦ q.1 i = i).map emb := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_map, emb]
      split_ifs with h1
      · constructor
        · intro heq
          refine ⟨⟨i.1, h1⟩, ?_, Fin.ext rfl⟩
          exact Fin.ext (by simpa using congr_arg Fin.val heq)
        · rintro ⟨j, hj, rfl⟩
          have hcongr : (⟨(emb j).1, h1⟩ : Fin (p + 1)) = j := Fin.ext rfl
          exact Fin.ext (by dsimp only; rw [hcongr]; exact congr_arg Fin.val hj)
      · constructor
        · intro heq
          have hv_lt := hv_sub ⟨i.1 - (p + 1), by omega⟩
          have hval : p + (q.2 ⟨i.1 - (p + 1), by omega⟩).1 = i.1 := congr_arg Fin.val heq
          dsimp only at hv_lt; omega
        · rintro ⟨j, _, rfl⟩
          have hemb : (emb j).1 = j.1 := rfl
          rw [hemb] at h1; have := j.isLt; omega
    have hcard_eq : #(univ.filter fun i : Fin n ↦ (if h1 : i.1 < p + 1 then
        (⟨(q.1 ⟨i.1, h1⟩).1, by have := (q.1 ⟨i.1, h1⟩).isLt; omega⟩ : Fin n)
        else (⟨p + (q.2 ⟨i.1 - (p + 1), by omega⟩).1, by
          have := (q.2 ⟨i.1 - (p + 1), by omega⟩).isLt; omega⟩ : Fin n)) = i) = k := by
      rw [hfix_set, card_map, hu_card]
    have hlast : lastFix (fun i : Fin n ↦ if h1 : i.1 < p + 1 then
        (⟨(q.1 ⟨i.1, h1⟩).1, by have := (q.1 ⟨i.1, h1⟩).isLt; omega⟩ : Fin n)
        else (⟨p + (q.2 ⟨i.1 - (p + 1), by omega⟩).1, by
          have := (q.2 ⟨i.1 - (p + 1), by omega⟩).isLt; omega⟩ : Fin n)) = p := by
      have hne_set : (univ.filter fun i : Fin n ↦ (if h1 : i.1 < p + 1 then
          (⟨(q.1 ⟨i.1, h1⟩).1, by have := (q.1 ⟨i.1, h1⟩).isLt; omega⟩ : Fin n)
          else (⟨p + (q.2 ⟨i.1 - (p + 1), by omega⟩).1, by
            have := (q.2 ⟨i.1 - (p + 1), by omega⟩).isLt; omega⟩ : Fin n)) = i).Nonempty := by
        refine ⟨⟨p, hp.2⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
        have h1 : p < p + 1 := Nat.lt_succ_self p
        simp only [h1, ↓reduceDIte]
        ext; dsimp only; exact hu_end
      dsimp only [lastFix]
      simp only [hne_set, ↓reduceDIte]
      refine le_antisymm ?_ ?_
      · refine Finset.max'_le _ hne_set (⟨p, hp.2⟩ : Fin n) fun j hj ↦ ?_
        simp only [mem_filter, mem_univ, true_and] at hj
        split_ifs at hj with h1
        · change j.1 ≤ (⟨p, hp.2⟩ : Fin n).1; dsimp only; omega
        · have hv_lt := hv_sub ⟨j.1 - (p + 1), by omega⟩
          have hval : p + (q.2 ⟨j.1 - (p + 1), by omega⟩).1 = j.1 := congr_arg Fin.val hj
          dsimp only at hv_lt; omega
      · exact le_max' _ (⟨p, hp.2⟩ : Fin n) (mem_filter.mpr ⟨mem_univ _, by
          have h1 : p < p + 1 := Nat.lt_succ_self p
          simp only [h1, ↓reduceDIte]; ext; dsimp only; exact hu_end⟩)
    exact ⟨⟨hmono, hcard_eq⟩, hlast⟩
  · simp only [mem_coe, mem_filter, mem_orderPres] at hf
    obtain ⟨⟨hf_mono, _⟩, hp_eq⟩ := hf
    have hne : (univ.filter fun j : Fin n ↦ f j = j).Nonempty := by
      by_contra h_emp
      dsimp only [lastFix] at hp_eq
      rw [dite_eq_right (fun h ↦ absurd h h_emp)] at hp_eq
      omega
    have hp_max : ((univ.filter fun j : Fin n ↦ f j = j).max' hne).1 = p := by
      dsimp only [lastFix] at hp_eq
      simp only [hne, ↓reduceDIte] at hp_eq
      exact hp_eq
    have hp_mem := mem_filter.mp (max'_mem _ hne)
    have hp_fix : f ⟨p, hp.2⟩ = ⟨p, hp.2⟩ := by
      have hcongr : (univ.filter fun j : Fin n ↦ f j = j).max' hne = ⟨p, hp.2⟩ := Fin.ext hp_max
      rw [← hcongr]; exact hp_mem.2
    have hle_p : ∀ i : Fin (p + 1), (f ⟨i.1, by omega⟩).1 < p + 1 := fun i ↦ by
      have hmono := hf_mono (Fin.mk_le_mk.mpr (by omega) :
        (⟨i.1, by omega⟩ : Fin n) ≤ ⟨p, hp.2⟩)
      rw [hp_fix] at hmono
      have hmono' : (f ⟨i.1, by omega⟩).1 ≤ (⟨p, hp.2⟩ : Fin n).1 := hmono
      dsimp only at hmono'
      omega
    have hsub_lt : ∀ i : Fin (n - 1 - p),
        (f ⟨p + 1 + i.1, by omega⟩).1 - p < n - 1 - p + 1 := fun i ↦ by
      have := (f ⟨p + 1 + i.1, by omega⟩).isLt
      omega
    ext i
    dsimp only
    by_cases h1 : i.1 < p + 1
    · have hlt := hle_p ⟨i.1, h1⟩
      simp only [h1, ↓reduceDIte, hlt]
    · have hlt := hsub_lt ⟨i.1 - (p + 1), by omega⟩
      simp only [h1, ↓reduceDIte, hlt]
      have hge_p : p ≤ (f ⟨p + 1 + (i.1 - (p + 1)), by omega⟩).1 := by
        have := hf_mono (Fin.mk_le_mk.mpr (by omega) :
          (⟨p, hp.2⟩ : Fin n) ≤ ⟨p + 1 + (i.1 - (p + 1)), by omega⟩)
        rw [hp_fix] at this
        have this' : (⟨p, hp.2⟩ : Fin n).1 ≤
            (f ⟨p + 1 + (i.1 - (p + 1)), by omega⟩).1 := this
        dsimp only at this'
        exact this'
      have hcongr : (⟨p + 1 + (i.1 - (p + 1)), by omega⟩ : Fin n) = i :=
        Fin.ext (by dsimp only; omega)
      rw [hcongr] at hge_p
      rw [hcongr]
      omega
  · simp only [mem_coe, mem_product, mem_orderPresFixEnd, mem_subDiag] at hq
    ext1
    · ext i
      dsimp only
      have h1 : i.1 < p + 1 := i.isLt
      have hlt' : (q.1 ⟨i.1, h1⟩).1 < p + 1 := (q.1 ⟨i.1, h1⟩).isLt
      simp only [h1, ↓reduceDIte, hlt']
    · ext i
      dsimp only
      have h1 : ¬ p + 1 + i.1 < p + 1 := by omega
      have hlt' : p + (q.2 ⟨p + 1 + i.1 - (p + 1), by omega⟩).1 - p < n - 1 - p + 1 := by
        have := (q.2 ⟨p + 1 + i.1 - (p + 1), by omega⟩).isLt; omega
      simp only [h1, ↓reduceDIte, hlt']
      have hcongr : (⟨p + 1 + i.1 - (p + 1), by omega⟩ : Fin (n - 1 - p)) = i :=
        Fin.ext (by dsimp only; omega)
      rw [hcongr]
      omega

/-! ### Theorem 2.12: Indecomposable maps in `𝒪_n` -/

/-- The number of indecomposable maps in `𝒪_n` (`numOrbits f = 1`) is the Catalan number `C_n`. -/
theorem card_indecomposable_orderPres (n : ℕ) (hn : 1 ≤ n) :
    #{f ∈ orderPres n | numOrbits f = 1} = catalan n := by
  rw [card_orderPres_numOrbits n 1 le_rfl hn]
  have h11 := catalanConv_add 1 1 (n - 1)
  simp only [catalanConv_one] at h11
  rw [h11, ← Fin.sum_univ_eq_sum_range (fun a ↦ catalan a * catalan (n - 1 - a)), ← catalan_succ]
  congr 1; omega

/-- **Theorem 2.12.** For `n ≥ 1`, the probability that a random member of `𝒪_n` is
indecomposable is `2 / (n + 1)`. -/
theorem theorem_2_12 (n : ℕ) (hn : 1 ≤ n) :
    (#{f ∈ orderPres n | numOrbits f = 1} : ℚ) / #(orderPres n) = 2 / (n + 1 : ℚ) := by
  rw [card_indecomposable_orderPres n hn, result_1_2 n hn]
  have hc := catalan_eq_centralBinom_div n
  have hcb : Nat.centralBinom n = (2 * n).choose n := Nat.centralBinom_eq_two_mul_choose n
  have hsucc := succ_mul_choose_eq' (2 * n - 1) (n - 1)
  rw [show 2 * n - 1 + 1 = 2 * n by omega, show n - 1 + 1 = n by omega] at hsucc
  have hpos : (0 : ℚ) < ((2 * n - 1).choose (n - 1) : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : n - 1 ≤ 2 * n - 1)
  have hq1 : (catalan n : ℚ) * (n + 1) = ((2 * n).choose n : ℚ) := by
    exact_mod_cast (by
      rw [← hcb, hc]
      exact Nat.div_mul_cancel (Nat.succ_dvd_centralBinom n))
  have hq2 : (2 * (n : ℚ)) * ((2 * n - 1).choose (n - 1) : ℚ) =
      (n : ℚ) * ((2 * n).choose n : ℚ) := by exact_mod_cast hsucc
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  have hcb_q : ((2 * n).choose n : ℚ) = 2 * ((2 * n - 1).choose (n - 1) : ℚ) := by
    rw [← mul_left_inj' hn0]; linarith [hq2]
  rw [div_eq_div_iff hpos.ne' (by positivity), hq1.trans hcb_q]

/-! ### Theorem 2.11: Expected number of orbits on `𝒪_n` -/

theorem catalanConv_two_mul_eq_diff (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    catalanConv (2 * k) (n - k) =
      (2 * n - 1).choose (n - k) -
        if k < n then (2 * n - 1).choose (n - k - 1) else 0 := by
  have hmul := mul_catalanConv (2 * k) (n - k) (by omega)
  rw [show 2 * (n - k) + 2 * k = 2 * n by omega] at hmul
  split_ifs with hlt
  · have h1 := succ_mul_choose_eq' (2 * n - 1) (n - k - 1)
    rw [show 2 * n - 1 + 1 = 2 * n by omega, show n - k - 1 + 1 = n - k by omega] at h1
    have h2 : (2 * n) * (2 * n - 1).choose (n - k) =
        (n + k) * (2 * n).choose (n - k) := by
      have hsym1 : (2 * n - 1).choose (n - k) = (2 * n - 1).choose (n + k - 1) := by
        rw [show 2 * n - 1 = (n - k) + (n + k - 1) by omega, Nat.choose_symm_add]
      have hsym2 : (2 * n).choose (n - k) = (2 * n).choose (n + k) := by
        rw [show 2 * n = (n - k) + (n + k) by omega, Nat.choose_symm_add]
      have h' := succ_mul_choose_eq' (2 * n - 1) (n + k - 1)
      rw [show 2 * n - 1 + 1 = 2 * n by omega, show n + k - 1 + 1 = n + k by omega] at h'
      rw [hsym1, hsym2]; exact h'
    have hle : (2 * n - 1).choose (n - k - 1) ≤ (2 * n - 1).choose (n - k) := by
      refine (choose_le_choose_succ (2 * n - 1) (n - k - 1) (by omega)).trans_eq ?_
      rw [show n - k - 1 + 1 = n - k by omega]
    have hkn_cast : ((n - k : ℕ) : ℤ) = (n : ℤ) - k := Nat.cast_sub hkn
    zify [hle] at *
    rw [hkn_cast] at h1
    nlinarith
  · obtain rfl : k = n := by omega
    simp [catalanConv_zero_right]

/-- The total number of orbits summed over `𝒪_n` is `4^(n - 1)` for `n ≥ 1`. -/
theorem sum_numOrbits_orderPres (n : ℕ) (hn : 1 ≤ n) :
    ∑ f ∈ orderPres n, numOrbits f = 4 ^ (n - 1) := by
  have hfib : ∑ f ∈ orderPres n, numOrbits f =
      ∑ k ∈ Icc 1 n, k * #{f ∈ orderPres n | numOrbits f = k} := by
    have hle : ∀ f ∈ orderPres n, numOrbits f ∈ Icc 1 n := fun f hf ↦ by
      rw [mem_orderPres] at hf
      rw [mem_Icc, numOrbits_eq_card_fixedPoints hf, Fintype.card_subtype]
      have hne : (univ.filter fun j : Fin n ↦ f j = j).Nonempty := by
        obtain ⟨p, hp, _⟩ := last_fix_orderPres f hf (by omega)
        exact ⟨p, mem_filter.mpr ⟨mem_univ _, hp⟩⟩
      exact ⟨card_pos.mpr hne,
        by simpa [card_fin] using card_le_univ (univ.filter fun j : Fin n ↦ f j = j)⟩
    rw [← Finset.sum_fiberwise_of_maps_to hle (fun f ↦ numOrbits f)]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [sum_congr rfl fun f hf ↦ (mem_filter.mp hf).2, sum_const, smul_eq_mul, mul_comm]
  rw [hfib]
  have hdiff : ∑ k ∈ Icc 1 n, k * #{f ∈ orderPres n | numOrbits f = k} =
      ∑ k ∈ Icc 1 n, k * ((2 * n - 1).choose (n - k) -
        if k < n then (2 * n - 1).choose (n - k - 1) else 0) := by
    refine sum_congr rfl fun k hk ↦ ?_
    rw [mem_Icc] at hk
    rw [card_orderPres_numOrbits n k hk.1 hk.2, catalanConv_two_mul_eq_diff n k hk.1 hk.2]
  rw [hdiff]
  have htel : ∑ k ∈ Icc 1 n, k * ((2 * n - 1).choose (n - k) -
        if k < n then (2 * n - 1).choose (n - k - 1) else 0) =
      ∑ j ∈ range n, (2 * n - 1).choose j := by
    have hcast : ((∑ k ∈ Icc 1 n, k * ((2 * n - 1).choose (n - k) -
        if k < n then (2 * n - 1).choose (n - k - 1) else 0) : ℕ) : ℤ) =
        (∑ j ∈ range n, (2 * n - 1).choose j : ℕ) := by
      rw [Nat.cast_sum, Nat.cast_sum]
      have hterm : ∀ k ∈ Icc 1 n,
          ((k * ((2 * n - 1).choose (n - k) -
            if k < n then (2 * n - 1).choose (n - k - 1) else 0) : ℕ) : ℤ) =
          (k : ℤ) * ((2 * n - 1).choose (n - k) : ℤ) -
            (k : ℤ) * (if k < n then ((2 * n - 1).choose (n - k - 1) : ℤ) else 0) := by
        intro k hk
        rw [mem_Icc] at hk
        split_ifs with hlt
        · have hle : (2 * n - 1).choose (n - k - 1) ≤ (2 * n - 1).choose (n - k) := by
            refine (choose_le_choose_succ (2 * n - 1) (n - k - 1) (by omega)).trans_eq ?_
            rw [show n - k - 1 + 1 = n - k by omega]
          rw [Nat.cast_mul, Nat.cast_sub hle]; ring
        · simp
      rw [sum_congr rfl hterm, sum_sub_distrib]
      have hshift : ∑ k ∈ Icc 1 n, (k : ℤ) *
          (if k < n then ((2 * n - 1).choose (n - k - 1) : ℤ) else 0) =
          ∑ k ∈ Icc 1 n, ((k - 1 : ℕ) : ℤ) * ((2 * n - 1).choose (n - k) : ℤ) := by
        have hs1 : ∑ k ∈ Icc 1 n, (k : ℤ) *
            (if k < n then ((2 * n - 1).choose (n - k - 1) : ℤ) else 0) =
            ∑ k ∈ Ico 1 n, (k : ℤ) * ((2 * n - 1).choose (n - (k + 1)) : ℤ) := by
          rw [← Finset.Ico_succ_right_eq_Icc 1 n, Order.succ_eq_add_one,
            Finset.sum_Ico_succ_top hn]
          simp only [lt_self_iff_false, ↓reduceIte, mul_zero, add_zero]
          refine sum_congr rfl fun k hk ↦ ?_
          rw [mem_Ico] at hk
          simp only [hk.2, ↓reduceIte, show n - k - 1 = n - (k + 1) by omega]
        have hs2 : ∑ k ∈ Icc 1 n, ((k - 1 : ℕ) : ℤ) * ((2 * n - 1).choose (n - k) : ℤ) =
            ∑ k ∈ Ico 1 n, (k : ℤ) * ((2 * n - 1).choose (n - (k + 1)) : ℤ) := by
          rw [← Finset.Ico_succ_right_eq_Icc 1 n, Order.succ_eq_add_one,
            Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < n + 1)]
          simp only [Nat.sub_self, Nat.cast_zero, zero_mul, zero_add]
          rw [← Finset.sum_Ico_add
            (fun k ↦ ((k - 1 : ℕ) : ℤ) * ((2 * n - 1).choose (n - k) : ℤ)) 1 n 1]
          refine sum_congr rfl fun k _ ↦ ?_
          simp only [add_comm 1, Nat.add_sub_cancel]
        rw [hs1, hs2]
      rw [hshift, ← sum_sub_distrib]
      have hsimp : ∑ k ∈ Icc 1 n, ((k : ℤ) * ((2 * n - 1).choose (n - k) : ℤ) -
          ((k - 1 : ℕ) : ℤ) * ((2 * n - 1).choose (n - k) : ℤ)) =
          ∑ k ∈ Icc 1 n, ((2 * n - 1).choose (n - k) : ℤ) := by
        refine sum_congr rfl fun k hk ↦ ?_
        rw [mem_Icc] at hk
        rw [Nat.cast_sub hk.1, Nat.cast_one]
        ring
      rw [hsimp]
      refine Finset.sum_bij (fun k _ ↦ n - k) (fun k hk ↦ ?_) (fun k1 hk1 k2 hk2 h ↦ ?_)
        (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
      · rw [mem_Icc] at hk; rw [mem_range]; omega
      · rw [mem_Icc] at hk1 hk2; omega
      · rw [mem_range] at hj
        exact ⟨n - j, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    exact_mod_cast hcast
  rw [htel]
  have h2sum : 2 * ∑ j ∈ range n, (2 * n - 1).choose j = 2 ^ (2 * n - 1) := by
    have hfull := Nat.sum_range_choose (2 * n - 1)
    have hsplit : ∑ j ∈ range (2 * n), (2 * n - 1).choose j =
        (∑ j ∈ range n, (2 * n - 1).choose j) +
          ∑ j ∈ Ico n (2 * n), (2 * n - 1).choose j := by
      rw [Finset.range_eq_Ico,
        ← Finset.sum_Ico_consecutive (fun j ↦ (2 * n - 1).choose j)
          (by omega : 0 ≤ n) (by omega : n ≤ 2 * n), ← Finset.range_eq_Ico]
    rw [show 2 * n - 1 + 1 = 2 * n by omega] at hfull
    have hsym : ∑ j ∈ Ico n (2 * n), (2 * n - 1).choose j =
        ∑ j ∈ range n, (2 * n - 1).choose j := by
      refine Finset.sum_bij (fun j _ ↦ 2 * n - 1 - j) (fun j hj ↦ ?_) (fun j1 hj1 j2 hj2 h ↦ ?_)
        (fun i hi ↦ ?_) (fun j hj ↦ ?_)
      · rw [mem_Ico] at hj; rw [mem_range]; omega
      · rw [mem_Ico] at hj1 hj2; omega
      · rw [mem_range] at hi
        exact ⟨2 * n - 1 - i, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · rw [mem_Ico] at hj
        exact (Nat.choose_symm (by omega : j ≤ 2 * n - 1)).symm
    rw [hsplit, hsym] at hfull
    omega
  have hpow : 2 ^ (2 * n - 1) = 2 * 4 ^ (n - 1) := by
    rw [show 2 * n - 1 = 2 * (n - 1) + 1 by omega, pow_succ', pow_mul]
    norm_num
  omega

/-- **Theorem 2.11 (exact mean).** For `n ≥ 1`, the expected number of orbits of a random member
of `𝒪_n` is `4^(n - 1) / C(2n - 1, n - 1)`. -/
theorem theorem_2_11_mean (n : ℕ) (hn : 1 ≤ n) :
    (∑ f ∈ orderPres n, (numOrbits f : ℚ)) / #(orderPres n) =
      (4 : ℚ) ^ (n - 1) / ((2 * n - 1).choose (n - 1) : ℚ) := by
  rw [← Nat.cast_sum, sum_numOrbits_orderPres n hn, result_1_2 n hn]
  push_cast
  rfl

/-- Quantitative Stirling bound: for `n ≥ 1`, `0 ≤ log (stirlingSeq n) - log √π ≤ 1 / (12 * n)`. -/
theorem stirlingSeq_log_bound (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ Real.log (Stirling.stirlingSeq n) - Real.log √Real.pi ∧
      Real.log (Stirling.stirlingSeq n) - Real.log √Real.pi ≤ 1 / (12 * n : ℝ) := by
  have hsqrt_pos : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hle_sqrt : ∀ k : ℕ, 1 ≤ k → √Real.pi ≤ Stirling.stirlingSeq k := fun k hk ↦
    Stirling.sqrt_pi_le_stirlingSeq (by omega : k ≠ 0)
  refine ⟨sub_nonneg.mpr (Real.log_le_log hsqrt_pos (hle_sqrt n hn)), ?_⟩
  have hdiff : ∀ k : ℕ, 1 ≤ k →
      Real.log (Stirling.stirlingSeq k) - Real.log (Stirling.stirlingSeq (k + 1)) ≤
        1 / (12 * k : ℝ) - 1 / (12 * (k + 1) : ℝ) := fun k hk ↦ by
    have h := Stirling.log_stirlingSeq_sdiff_le k
    refine h.trans_eq ?_
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    field_simp; ring
  have htel : ∀ N : ℕ,
      Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + N)) ≤
        1 / (12 * n : ℝ) - 1 / (12 * (n + N : ℝ)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have h1 := hdiff (n + N) (by omega)
      have hcast1 : ((n + N : ℕ) : ℝ) = n + N := by push_cast; ring
      have hcast2 : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
      rw [hcast1] at h1
      rw [← add_assoc, hcast2, ← add_assoc (n : ℝ) (N : ℝ) 1]
      linarith
  have htend : Filter.Tendsto (fun N : ℕ ↦
      Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + N)))
      Filter.atTop (nhds (Real.log (Stirling.stirlingSeq n) - Real.log √Real.pi)) := by
    refine Filter.Tendsto.const_sub _ ?_
    refine (Real.continuousAt_log hsqrt_pos.ne').tendsto.comp ?_
    refine Stirling.tendsto_stirlingSeq_sqrt_pi.comp ?_
    exact Filter.tendsto_atTop_mono (fun k ↦ Nat.le_add_left k n) Filter.tendsto_id
  have htend_rhs : Filter.Tendsto (fun N : ℕ ↦ (1 / (12 * n : ℝ) - 1 / (12 * (n + N : ℝ))))
      Filter.atTop (nhds (1 / (12 * n : ℝ) - 0)) := by
    refine Filter.Tendsto.const_sub _ ?_
    have hlim : Filter.Tendsto (fun N : ℕ ↦ 12 * ((n : ℝ) + N)) Filter.atTop Filter.atTop := by
      refine Filter.Tendsto.const_mul_atTop (by norm_num) ?_
      exact Filter.tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop hlim
  rw [sub_zero] at htend_rhs
  exact le_of_tendsto_of_tendsto htend htend_rhs (Filter.Eventually.of_forall htel)

/-- **Theorem 2.11 (asymptotic).** `E(Z_n) - √(n π) / 2 → 0` as `n → ∞`. -/
theorem theorem_2_11_asymptotic :
    Filter.Tendsto (fun n : ℕ ↦
      (∑ f ∈ orderPres n, (numOrbits f : ℝ)) / #(orderPres n) - √(n * Real.pi) / 2)
      Filter.atTop (nhds 0) := by
  have heq : ∀ n : ℕ, 1 ≤ n →
      (∑ f ∈ orderPres n, (numOrbits f : ℝ)) / #(orderPres n) =
        (√n / 2) * (Stirling.stirlingSeq n ^ 2 / Stirling.stirlingSeq (2 * n)) := by
    intro n hn
    have hq := theorem_2_11_mean n hn
    have hr : (∑ f ∈ orderPres n, (numOrbits f : ℝ)) / #(orderPres n) =
        (4 : ℝ) ^ (n - 1) / ((2 * n - 1).choose (n - 1) : ℝ) := by
      have hqr := congr_arg ((↑) : ℚ → ℝ) hq
      push_cast at hqr
      exact hqr
    rw [hr]
    have hsucc := succ_mul_choose_eq' (2 * n - 1) (n - 1)
    rw [show 2 * n - 1 + 1 = 2 * n by omega, show n - 1 + 1 = n by omega] at hsucc
    have hcb : (2 * n).choose n * (Nat.factorial n * Nat.factorial n) = Nat.factorial (2 * n) := by
      have := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
      rwa [show 2 * n - n = n by omega, mul_assoc] at this
    have hn_pos : (0 : ℝ) < n := by positivity
    have hst1 : Stirling.stirlingSeq n =
        (Nat.factorial n : ℝ) / (√(2 * n) * ((n : ℝ) / Real.exp 1) ^ n) := by
      rw [Stirling.stirlingSeq]
    have hst2 : Stirling.stirlingSeq (2 * n) =
        (Nat.factorial (2 * n) : ℝ) /
          (√(2 * (2 * n)) * ((2 * (n : ℝ)) / Real.exp 1) ^ (2 * n)) := by
      rw [Stirling.stirlingSeq]; push_cast; rfl
    have hchoose_pos : (0 : ℝ) < ((2 * n - 1).choose (n - 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : n - 1 ≤ 2 * n - 1)
    have hsucc_r : (2 * (n : ℝ)) * ((2 * n - 1).choose (n - 1) : ℝ) =
        (n : ℝ) * ((2 * n).choose n : ℝ) := by exact_mod_cast hsucc
    have hcb_r : ((2 * n).choose n : ℝ) * ((Nat.factorial n : ℝ) * (Nat.factorial n : ℝ)) =
        (Nat.factorial (2 * n) : ℝ) := by exact_mod_cast hcb
    have hfact1 : (Nat.factorial n : ℝ) =
        Stirling.stirlingSeq n * (√(2 * n) * ((n : ℝ) / Real.exp 1) ^ n) := by
      rw [hst1]
      have hden : √(2 * n) * ((n : ℝ) / Real.exp 1) ^ n ≠ 0 := by positivity
      field_simp
    have hfact2 : (Nat.factorial (2 * n) : ℝ) =
        Stirling.stirlingSeq (2 * n) *
          (√(2 * (2 * n)) * ((2 * (n : ℝ)) / Real.exp 1) ^ (2 * n)) := by
      rw [hst2]
      have hden : √(2 * (2 * n)) * ((2 * (n : ℝ)) / Real.exp 1) ^ (2 * n) ≠ 0 := by positivity
      field_simp
    have hsqrt2 : √(2 * (2 * (n : ℝ))) = 2 * √n := by
      rw [show 2 * (2 * (n : ℝ)) = 2 ^ 2 * n by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have hpow2 : ((2 * (n : ℝ)) / Real.exp 1) ^ (2 * n) =
        (4 : ℝ) ^ n * ((n : ℝ) / Real.exp 1) ^ (2 * n) := by
      rw [show (2 * (n : ℝ)) / Real.exp 1 = 2 * ((n : ℝ) / Real.exp 1) by ring, mul_pow, pow_mul]
      norm_num
    have h4pow : (4 : ℝ) ^ n = 4 * (4 : ℝ) ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    have hsq_n : √(2 * (n : ℝ)) ^ 2 = 2 * n := Real.sq_sqrt (by positivity)
    rw [div_eq_iff hchoose_pos.ne']
    have hchoose_eq : ((2 * n - 1).choose (n - 1) : ℝ) = ((2 * n).choose n : ℝ) / 2 := by
      rw [← mul_left_inj' hn_pos.ne']
      linarith [hsucc_r]
    rw [hchoose_eq]
    have hcb_div : ((2 * n).choose n : ℝ) =
        (Nat.factorial (2 * n) : ℝ) / ((Nat.factorial n : ℝ) ^ 2) := by
      rw [eq_div_iff (by positivity), ← hcb_r]; ring
    rw [hcb_div, hfact1, hfact2, hsqrt2, hpow2, h4pow]
    have hpow_2n : ((n : ℝ) / Real.exp 1) ^ (2 * n) = (((n : ℝ) / Real.exp 1) ^ n) ^ 2 := by
      rw [pow_mul']
    have hsp : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hst1_pos : 0 < Stirling.stirlingSeq n :=
      lt_of_lt_of_le hsp (Stirling.sqrt_pi_le_stirlingSeq (by omega))
    have hst2_pos : 0 < Stirling.stirlingSeq (2 * n) :=
      lt_of_lt_of_le hsp (Stirling.sqrt_pi_le_stirlingSeq (by omega))
    simp only [mul_pow, hsq_n, ← hpow_2n]
    field_simp
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hbound : ∀ n : ℕ, 1 ≤ n →
      |(∑ f ∈ orderPres n, (numOrbits f : ℝ)) / #(orderPres n) - √(n * Real.pi) / 2| ≤
        (√Real.pi / 6) / √n := by
    intro n hn
    rw [heq n hn, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ n)]
    have h1 := stirlingSeq_log_bound n hn
    have h2 := stirlingSeq_log_bound (2 * n) (by omega)
    set δ : ℝ := 2 * (Real.log (Stirling.stirlingSeq n) - Real.log √Real.pi) -
      (Real.log (Stirling.stirlingSeq (2 * n)) - Real.log √Real.pi)
    have hδ_abs : |δ| ≤ 1 / (6 * n : ℝ) := by
      have hn_pos : (0 : ℝ) < n := by positivity
      rw [abs_le]
      constructor
      · have hle2n : (6 * (n : ℝ)) ≤ 12 * ((2 * n : ℕ) : ℝ) := by push_cast; linarith
        have hle_div : (1 : ℝ) / (12 * ((2 * n : ℕ) : ℝ)) ≤ 1 / (6 * n) :=
          one_div_le_one_div_of_le (by positivity) hle2n
        linarith [h1.1, h2.2, hle_div]
      · linarith [h1.2, h2.1, show 2 * (1 / (12 * (n : ℝ))) = 1 / (6 * n) by ring]
    have hδ_lt1 : |δ| ≤ 1 := hδ_abs.trans (by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [div_le_one (by positivity)]; linarith)
    have hexp_eq : Stirling.stirlingSeq n ^ 2 / Stirling.stirlingSeq (2 * n) =
        √Real.pi * Real.exp δ := by
      have hsp : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
      have hs1 : 0 < Stirling.stirlingSeq n :=
        lt_of_lt_of_le hsp (Stirling.sqrt_pi_le_stirlingSeq (by omega))
      have hs2 : 0 < Stirling.stirlingSeq (2 * n) :=
        lt_of_lt_of_le hsp (Stirling.sqrt_pi_le_stirlingSeq (by omega))
      dsimp only [δ]
      rw [show 2 * (Real.log (Stirling.stirlingSeq n) - Real.log √Real.pi) -
          (Real.log (Stirling.stirlingSeq (2 * n)) - Real.log √Real.pi) =
          ((2 : ℕ) : ℝ) * Real.log (Stirling.stirlingSeq n) -
            Real.log (Stirling.stirlingSeq (2 * n)) - Real.log √Real.pi by norm_num; ring,
        Real.exp_sub, Real.exp_sub, Real.exp_nat_mul, Real.exp_log hs1,
        Real.exp_log hs2, Real.exp_log hsp]
      field_simp
    rw [hexp_eq]
    have hfac : (√(n : ℝ) / 2) * (√Real.pi * Real.exp δ) - √(n : ℝ) * √Real.pi / 2 =
        (√(n : ℝ) * √Real.pi / 2) * (Real.exp δ - 1) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (by positivity)]
    have hexp_b := Real.abs_exp_sub_one_le hδ_lt1
    have hmul_b : (√(n : ℝ) * √Real.pi / 2) * |Real.exp δ - 1| ≤
        (√(n : ℝ) * √Real.pi / 2) * (2 * |δ|) :=
      mul_le_mul_of_nonneg_left hexp_b (by positivity)
    refine hmul_b.trans ?_
    have hmul_b2 : (√(n : ℝ) * √Real.pi / 2) * (2 * |δ|) ≤
        (√(n : ℝ) * √Real.pi / 2) * (2 * (1 / (6 * n : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ_abs (by norm_num)) (by positivity)
    refine hmul_b2.trans_eq ?_
    have hn_pos : (0 : ℝ) < n := by positivity
    have hsq : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt (by positivity)
    field_simp
    nlinarith [hsq]
  have htend_b : Filter.Tendsto (fun n : ℕ ↦ (√Real.pi / 6) / √n) Filter.atTop (nhds 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    rw [Filter.tendsto_atTop]
    intro B
    refine Filter.eventually_atTop.mpr ⟨Nat.ceil (max B 0 ^ 2), fun n hn ↦ ?_⟩
    have hle : max B 0 ^ 2 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    exact (le_max_left B 0).trans (Real.le_sqrt_of_sq_le hle)
  exact squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨1, hbound⟩) htend_b

end Papers.arxiv_2611_15369
