module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter M. Higgins, "Combinatorial results
   for semigroups of order-preserving mappings", arXiv:2611.15369 (v1),
   https://arxiv.org/licenses/by/4.0/. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_15369.Section2Orbits
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Section 3 (Orbits and Idempotents on `𝒞_n`)

Results from Section 3 of Higgins, *Combinatorial results for semigroups of order-preserving
mappings*:

- `card_decOrderPres_numOrbits`, `lemma_3_4_formula`, `lemma_3_4_recurrence`:
  **Lemma 3.4.** `N_C(n, k) = #{f ∈ 𝒞_n | numOrbits f = k} = k / (2n - k) * C(2n - k, n)` and
  the recurrence `N_C(n + 1, k) = N_C(n, k - 1) + N_C(n + 1, k + 1)`.
- `probDecOrbits`, `theorem_3_8_formula`, `theorem_3_8_tendsto`, `theorem_3_8_moments`,
  `theorem_3_8_mean_variance`, `theorem_3_8_lim_mode`:
  **Theorem 3.8.** Exact distribution (3.9), convergence in distribution and moments to
  `p_k = k / 2^{k+1}`, limiting mean `3`, limiting variance `4` (std. dev. `2`), and
  bimodality at `k = 1, 2`.
- `lemma_3_11_lt`, `lemma_3_11_ge`:
  **Lemma 3.11.** For `n > 2`, `p_C(n, k) > k / 2^{k+1}` for `k ∈ {1, 2, 3}` and `<` for `k ≥ 4`.
- `card_idempotent_decOrderPres`, `theorem_3_19`:
  **Theorem 3.19.** `|E(𝒞_n)| = 2^{n - 1}` and `R_n ~ √(π n)(n + 1) / 2^{n + 1}`.
-/

public section

open Finset Filter Topology

namespace Papers.arxiv_2611_15369

/-! ### Lemma 3.4: Orbit counts on `𝒞_n` -/

open scoped Classical in
/-- **Lemma 3.4 (convolution count).** For `1 ≤ k ≤ n`,
`N_C(n, k) = #{f ∈ 𝒞_n | numOrbits f = k} = catalanConv k (n - k)`. -/
theorem card_decOrderPres_numOrbits (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    #{f ∈ decOrderPres n | numOrbits f = k} = catalanConv k (n - k) := by
  induction k, hk using Nat.le_induction generalizing n with
  | base =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hkn
    rw [Nat.add_sub_cancel, card_indecomposable_decOrderPres, catalanConv_one]
  | succ k hk ih =>
    have hconv : catalanConv (k + 1) (n - (k + 1)) =
        ∑ q ∈ Ico k n, catalanConv k (q - k) * catalan (n - q - 1) := by
      rw [catalanConv_add k 1 (n - (k + 1))]
      refine sum_nbij' (fun j ↦ j + k) (fun q ↦ q - k)
        (fun j hj ↦ by rw [mem_range] at hj; rw [mem_Ico]; omega)
        (fun q hq ↦ by rw [mem_Ico] at hq; rw [mem_range]; omega)
        (fun j _ ↦ by omega) (fun q hq ↦ by rw [mem_Ico] at hq; omega)
        (fun j hj ↦ by
          rw [mem_range] at hj
          simp only [catalanConv_one, show j + k - k = j by omega,
            show n - (j + k) - 1 = n - (k + 1) - j by omega])
    rw [hconv]
    let lastF : (Fin n → Fin n) → ℕ := fun f ↦
      if h : (univ.filter fun j : Fin n ↦ f j = j).Nonempty then
        ((univ.filter fun j : Fin n ↦ f j = j).max' h).1
      else n
    have hfib : ∀ f ∈ ({f ∈ decOrderPres n | numOrbits f = k + 1} : Finset _),
        lastF f ∈ Ico k n := by
      intro f hf
      rw [mem_filter] at hf
      have hf_mono : Monotone f := (mem_decOrderPres.mp hf.1).1
      have hcard : #{j : Fin n | f j = j} = k + 1 := by
        rw [← numOrbits_eq_card_fix hf_mono, hf.2]
      have hne : (univ.filter fun j : Fin n ↦ f j = j).Nonempty :=
        card_pos.mp (by rw [hcard]; omega)
      set m := (univ.filter fun j : Fin n ↦ f j = j).max' hne
      have hm_eq : lastF f = m.1 := by
        dsimp only [lastF]
        simp only [hne, ↓reduceDIte]
        rfl
      rw [hm_eq, mem_Ico]
      refine ⟨?_, m.isLt⟩
      have hle_card : k + 1 ≤ m.1 + 1 := by
        calc k + 1 = #{j : Fin n | f j = j} := hcard.symm
          _ ≤ #(range (m.1 + 1)) := by
            refine card_le_card_of_injOn Fin.val
              (fun j hj ↦ ?_) (fun a _ b _ h ↦ Fin.ext h)
            have hle := le_max' (univ.filter fun j : Fin n ↦ f j = j) j hj
            exact mem_coe.mpr (mem_range.mpr (Nat.lt_succ_of_le (Fin.le_def.mp hle)))
          _ = m.1 + 1 := card_range (m.1 + 1)
      omega
    rw [Finset.card_eq_sum_card_fiberwise hfib]
    refine sum_congr rfl fun q hq ↦ ?_
    rw [mem_Ico] at hq
    have hq_pos : 1 ≤ q := by omega
    have hnq_pos : 1 ≤ n - q := by omega
    have hih := ih q hq.1
    have hind := card_indecomposable_decOrderPres (n - q - 1)
    rw [show n - q - 1 + 1 = n - q by omega] at hind
    rw [← hih, ← hind, ← card_product]
    refine card_nbij'
      (fun f ↦
        (fun i : Fin q ↦
          if hlt : (f ⟨i.1, by omega⟩).1 < q then ⟨(f ⟨i.1, by omega⟩).1, hlt⟩ else ⟨0, hq_pos⟩,
         fun i : Fin (n - q) ↦
          if hge : q ≤ (f ⟨q + i.1, by omega⟩).1 ∧ (f ⟨q + i.1, by omega⟩).1 < n then
            ⟨(f ⟨q + i.1, by omega⟩).1 - q, by omega⟩
          else ⟨0, hnq_pos⟩))
      (fun p i ↦
        if hi : i.1 < q then ⟨(p.1 ⟨i.1, hi⟩).1, by have := (p.1 ⟨i.1, hi⟩).isLt; omega⟩
        else ⟨q + (p.2 ⟨i.1 - q, by omega⟩).1, by have := (p.2 ⟨i.1 - q, by omega⟩).isLt; omega⟩)
      (fun f hf ↦ ?_) (fun p hp ↦ ?_) (fun f hf ↦ ?_) (fun p hp ↦ ?_)
    · simp only [mem_coe, mem_filter, mem_product] at hf ⊢
      obtain ⟨⟨hf_dec, hf_orb⟩, hlast⟩ := hf
      obtain ⟨hf_mono, hf_le⟩ := mem_decOrderPres.mp hf_dec
      have hf_fix_card : #{j : Fin n | f j = j} = k + 1 := by
        rw [← numOrbits_eq_card_fix hf_mono, hf_orb]
      have hne : ({j : Fin n | f j = j} : Finset (Fin n)).Nonempty :=
        card_pos.mp (by rw [hf_fix_card]; omega)
      have hq_fix : f ⟨q, hq.2⟩ = ⟨q, hq.2⟩ := by
        have hmax := max'_mem ({j : Fin n | f j = j} : Finset (Fin n)) hne
        have hval : ({j : Fin n | f j = j} : Finset (Fin n)).max' hne = ⟨q, hq.2⟩ := by
          apply Fin.ext
          simpa [lastF, hne] using hlast
        rw [← hval]
        exact (mem_filter.mp hmax).2
      have hq_max : ∀ j : Fin n, f j = j → j.1 ≤ q := by
        intro j hj
        have hle := le_max' ({j : Fin n | f j = j} : Finset (Fin n)) j
          (mem_filter.mpr ⟨mem_univ _, hj⟩)
        have hval : (({j : Fin n | f j = j} : Finset (Fin n)).max' hne).1 = q := by
          simpa [lastF, hne] using hlast
        omega
      refine ⟨⟨mem_decOrderPres.mpr ⟨?_, ?_⟩, ?_⟩, ⟨mem_decOrderPres.mpr ⟨?_, ?_⟩, ?_⟩⟩
      · intro i1 i2 hi
        have h1 : (f ⟨i1.1, by omega⟩).1 < q :=
          lt_of_le_of_lt (Fin.le_def.mp (hf_le ⟨i1.1, by omega⟩)) i1.isLt
        have h2 : (f ⟨i2.1, by omega⟩).1 < q :=
          lt_of_le_of_lt (Fin.le_def.mp (hf_le ⟨i2.1, by omega⟩)) i2.isLt
        simp only [h1, h2, ↓reduceDIte, Fin.mk_le_mk]
        exact Fin.le_def.mp (hf_mono (Fin.mk_le_mk.mpr hi))
      · intro i
        have h1 : (f ⟨i.1, by omega⟩).1 < q :=
          lt_of_le_of_lt (Fin.le_def.mp (hf_le ⟨i.1, by omega⟩)) i.isLt
        simp only [h1, ↓reduceDIte]
        exact Fin.le_def.mp (hf_le ⟨i.1, by omega⟩)
      · have hmono1 : Monotone (fun i : Fin q ↦
            if hlt : (f ⟨i.1, by omega⟩).1 < q then (⟨(f ⟨i.1, by omega⟩).1, hlt⟩ : Fin q)
            else ⟨0, hq_pos⟩) := by
          intro i1 i2 hi
          have h1 : (f ⟨i1.1, by omega⟩).1 < q :=
            lt_of_le_of_lt (Fin.le_def.mp (hf_le ⟨i1.1, by omega⟩)) i1.isLt
          have h2 : (f ⟨i2.1, by omega⟩).1 < q :=
            lt_of_le_of_lt (Fin.le_def.mp (hf_le ⟨i2.1, by omega⟩)) i2.isLt
          simp only [h1, h2, ↓reduceDIte, Fin.mk_le_mk]
          exact Fin.le_def.mp (hf_mono (Fin.mk_le_mk.mpr hi))
        rw [numOrbits_eq_card_fix hmono1]
        have hbij : #{i : Fin q |
            (if hlt : (f ⟨i.1, by omega⟩).1 < q then ⟨(f ⟨i.1, by omega⟩).1, hlt⟩
             else ⟨0, hq_pos⟩) = i} + 1 = #{j : Fin n | f j = j} := by
          have : #{j : Fin n | f j = j} = #{j : Fin n | f j = j ∧ j.1 < q} + 1 := by
            have hpart : ({j : Fin n | f j = j} : Finset (Fin n)) =
                insert ⟨q, hq.2⟩ ({j : Fin n | f j = j ∧ j.1 < q} : Finset (Fin n)) := by
              ext j
              simp only [mem_insert, mem_filter, mem_univ, true_and]
              constructor
              · intro hj
                have hjq := hq_max j hj
                rcases eq_or_lt_of_le hjq with h | h
                · exact Or.inl (Fin.ext h)
                · exact Or.inr ⟨hj, h⟩
              · rintro (rfl | ⟨hj, _⟩)
                · exact hq_fix
                · exact hj
            rw [hpart, card_insert_of_notMem]
            simp [mem_filter]
          rw [this]
          congr 1
          refine card_nbij' (fun i ↦ ⟨i.1, by omega⟩)
            (fun j ↦ if hj : j.1 < q then ⟨j.1, hj⟩ else ⟨0, hq_pos⟩)
            (fun i hi ↦ ?_) (fun j hj ↦ ?_) (fun i _ ↦ by simp) (fun j hj ↦ ?_)
          · simp only [mem_coe, mem_filter, mem_univ, true_and] at hi ⊢
            have h1 : (f ⟨i.1, by omega⟩).1 < q :=
              lt_of_le_of_lt (Fin.le_def.mp (hf_le ⟨i.1, by omega⟩)) i.isLt
            simp only [h1, ↓reduceDIte] at hi
            exact ⟨Fin.ext (by simpa using congr_arg Fin.val hi), i.isLt⟩
          · simp only [mem_coe, mem_filter, mem_univ, true_and] at hj ⊢
            simp only [hj.2, ↓reduceDIte]
            have h1 : (f ⟨j.1, by omega⟩).1 < q :=
              lt_of_le_of_lt (Fin.le_def.mp (hf_le ⟨j.1, by omega⟩)) hj.2
            simp only [h1, ↓reduceDIte]
            exact Fin.ext (by simpa using congr_arg Fin.val hj.1)
          · simp only [mem_coe, mem_filter, mem_univ, true_and] at hj
            simp [hj.2]
        omega
      · intro i1 i2 hi
        have hle1 := hf_mono (show (⟨q, hq.2⟩ : Fin n) ≤ ⟨q + i1.1, by omega⟩ from
          Fin.mk_le_mk.mpr (by omega))
        have hle2 := hf_mono (show (⟨q, hq.2⟩ : Fin n) ≤ ⟨q + i2.1, by omega⟩ from
          Fin.mk_le_mk.mpr (by omega))
        rw [hq_fix] at hle1 hle2
        have hge1 : q ≤ (f ⟨q + i1.1, by omega⟩).1 ∧ (f ⟨q + i1.1, by omega⟩).1 < n :=
          ⟨Fin.le_def.mp hle1, (f ⟨q + i1.1, by omega⟩).isLt⟩
        have hge2 : q ≤ (f ⟨q + i2.1, by omega⟩).1 ∧ (f ⟨q + i2.1, by omega⟩).1 < n :=
          ⟨Fin.le_def.mp hle2, (f ⟨q + i2.1, by omega⟩).isLt⟩
        simp only [hge1, hge2, and_self, ↓reduceDIte, Fin.mk_le_mk]
        have hle := hf_mono (show (⟨q + i1.1, by omega⟩ : Fin n) ≤ ⟨q + i2.1, by omega⟩ from
          Fin.mk_le_mk.mpr (by omega))
        have hle' := Fin.le_def.mp hle
        omega
      · intro i
        have hle := hf_mono (show (⟨q, hq.2⟩ : Fin n) ≤ ⟨q + i.1, by omega⟩ from
          Fin.mk_le_mk.mpr (by omega))
        rw [hq_fix] at hle
        have hge : q ≤ (f ⟨q + i.1, by omega⟩).1 ∧ (f ⟨q + i.1, by omega⟩).1 < n :=
          ⟨Fin.le_def.mp hle, (f ⟨q + i.1, by omega⟩).isLt⟩
        simp only [hge, and_self, ↓reduceDIte]
        rw [Fin.le_def]
        dsimp only
        have := Fin.le_def.mp (hf_le ⟨q + i.1, by omega⟩)
        dsimp only at this
        omega
      · have hmono2 : Monotone (fun i : Fin (n - q) ↦
            if hge : q ≤ (f ⟨q + i.1, by omega⟩).1 ∧ (f ⟨q + i.1, by omega⟩).1 < n then
              (⟨(f ⟨q + i.1, by omega⟩).1 - q, by omega⟩ : Fin (n - q))
            else ⟨0, hnq_pos⟩) := by
          intro i1 i2 hi
          have hle1 := hf_mono (show (⟨q, hq.2⟩ : Fin n) ≤ ⟨q + i1.1, by omega⟩ from
            Fin.mk_le_mk.mpr (by omega))
          have hle2 := hf_mono (show (⟨q, hq.2⟩ : Fin n) ≤ ⟨q + i2.1, by omega⟩ from
            Fin.mk_le_mk.mpr (by omega))
          rw [hq_fix] at hle1 hle2
          have hge1 : q ≤ (f ⟨q + i1.1, by omega⟩).1 ∧ (f ⟨q + i1.1, by omega⟩).1 < n :=
            ⟨Fin.le_def.mp hle1, (f ⟨q + i1.1, by omega⟩).isLt⟩
          have hge2 : q ≤ (f ⟨q + i2.1, by omega⟩).1 ∧ (f ⟨q + i2.1, by omega⟩).1 < n :=
            ⟨Fin.le_def.mp hle2, (f ⟨q + i2.1, by omega⟩).isLt⟩
          simp only [hge1, hge2, and_self, ↓reduceDIte, Fin.mk_le_mk]
          have hle := Fin.le_def.mp (hf_mono (show (⟨q + i1.1, by omega⟩ : Fin n) ≤
            ⟨q + i2.1, by omega⟩ from Fin.mk_le_mk.mpr (by omega)))
          omega
        rw [numOrbits_eq_card_fix hmono2]
        have heq_zero : ({i : Fin (n - q) |
            (if hge : q ≤ (f ⟨q + i.1, by omega⟩).1 ∧ (f ⟨q + i.1, by omega⟩).1 < n then
               (⟨(f ⟨q + i.1, by omega⟩).1 - q, by omega⟩ : Fin (n - q))
             else ⟨0, hnq_pos⟩) = i} : Finset (Fin (n - q))) = {⟨0, hnq_pos⟩} := by
          ext i
          simp only [mem_filter, mem_univ, true_and, mem_singleton]
          have hle := hf_mono (show (⟨q, hq.2⟩ : Fin n) ≤ ⟨q + i.1, by omega⟩ from
            Fin.mk_le_mk.mpr (by omega))
          rw [hq_fix] at hle
          have hge : q ≤ (f ⟨q + i.1, by omega⟩).1 ∧ (f ⟨q + i.1, by omega⟩).1 < n :=
            ⟨Fin.le_def.mp hle, (f ⟨q + i.1, by omega⟩).isLt⟩
          simp only [hge, and_self, ↓reduceDIte]
          constructor
          · intro hi
            have hf_eq : f ⟨q + i.1, by omega⟩ = ⟨q + i.1, by omega⟩ := by
              apply Fin.ext
              have hval := congr_arg Fin.val hi
              have hge1 := hge.1
              dsimp only at hval ⊢
              omega
            have hle' := hq_max ⟨q + i.1, by omega⟩ hf_eq
            dsimp only at hle'
            exact Fin.ext (by dsimp only; omega)
          · rintro rfl
            apply Fin.ext
            simp [hq_fix]
        rw [heq_zero, card_singleton]
    · simp only [mem_coe, mem_product, mem_filter] at hp ⊢
      obtain ⟨⟨hp1_dec, hp1_orb⟩, ⟨hp2_dec, hp2_orb⟩⟩ := hp
      obtain ⟨hp1_mono, hp1_le⟩ := mem_decOrderPres.mp hp1_dec
      obtain ⟨hp2_mono, hp2_le⟩ := mem_decOrderPres.mp hp2_dec
      have hp2_zero : p.2 ⟨0, hnq_pos⟩ = ⟨0, hnq_pos⟩ :=
        Fin.ext (Nat.le_zero.mp (Fin.le_def.mp (hp2_le ⟨0, hnq_pos⟩)))
      have hmono_g : Monotone (fun i : Fin n ↦
          if hi : i.1 < q then (⟨(p.1 ⟨i.1, hi⟩).1, by have := (p.1 ⟨i.1, hi⟩).isLt; omega⟩ : Fin n)
          else (⟨q + (p.2 ⟨i.1 - q, by omega⟩).1,
            by have := (p.2 ⟨i.1 - q, by omega⟩).isLt; omega⟩ : Fin n)) := by
        intro i1 i2 hi
        dsimp only
        split_ifs with h1 h2 h2
        · exact Fin.mk_le_mk.mpr (Fin.le_def.mp (hp1_mono (Fin.mk_le_mk.mpr hi)))
        · have := (p.1 ⟨i1.1, h1⟩).isLt
          exact Fin.mk_le_mk.mpr (by omega)
        · omega
        · have hi' := Fin.le_def.mp hi
          exact Fin.mk_le_mk.mpr (by
            have := Fin.le_def.mp (hp2_mono (show (⟨i1.1 - q, by omega⟩ : Fin (n - q)) ≤
              ⟨i2.1 - q, by omega⟩ from Fin.mk_le_mk.mpr (by omega)))
            omega)
      have hle_g : ∀ i : Fin n,
          (if hi : i.1 < q then
            (⟨(p.1 ⟨i.1, hi⟩).1, by have := (p.1 ⟨i.1, hi⟩).isLt; omega⟩ : Fin n)
           else (⟨q + (p.2 ⟨i.1 - q, by omega⟩).1,
             by have := (p.2 ⟨i.1 - q, by omega⟩).isLt; omega⟩ : Fin n)) ≤ i := by
        intro i
        split_ifs with hi
        · exact Fin.mk_le_mk.mpr (Fin.le_def.mp (hp1_le ⟨i.1, hi⟩))
        · have hle2 := Fin.le_def.mp (hp2_le ⟨i.1 - q, by omega⟩)
          dsimp only at hle2
          have hi_ge : q ≤ i.1 := Nat.le_of_not_lt hi
          exact Fin.mk_le_mk.mpr (by omega)
      have hfix_q :
          (if hi : q < q then (⟨(p.1 ⟨q, hi⟩).1, by have := (p.1 ⟨q, hi⟩).isLt; omega⟩ : Fin n)
           else (⟨q + (p.2 ⟨q - q, by omega⟩).1,
             by have := (p.2 ⟨q - q, by omega⟩).isLt; omega⟩ : Fin n)) = ⟨q, hq.2⟩ := by
        simp only [lt_self_iff_false, ↓reduceDIte, Nat.sub_self, hp2_zero]
        exact Fin.ext (by simp)
      have hp2_no_pos : ∀ j : Fin (n - q), p.2 j = j → j.1 = 0 := by
        intro j hj
        rw [numOrbits_eq_card_fix hp2_mono] at hp2_orb
        have hsub : ({⟨0, hnq_pos⟩, j} : Finset (Fin (n - q))) ⊆
            ({x : Fin (n - q) | p.2 x = x} : Finset (Fin (n - q))) := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact mem_filter.mpr ⟨mem_univ _, hp2_zero⟩
          · exact mem_filter.mpr ⟨mem_univ _, hj⟩
        have hle2 := card_le_card hsub
        rw [hp2_orb] at hle2
        by_contra hne0
        have hpair : #({⟨0, hnq_pos⟩, j} : Finset (Fin (n - q))) = 2 :=
          card_pair (fun h ↦ hne0 (congr_arg Fin.val h).symm)
        omega
      have hfix_set :
          #{j : Fin n |
            (if hi : j.1 < q then ⟨(p.1 ⟨j.1, hi⟩).1, by have := (p.1 ⟨j.1, hi⟩).isLt; omega⟩
             else ⟨q + (p.2 ⟨j.1 - q, by omega⟩).1,
               by have := (p.2 ⟨j.1 - q, by omega⟩).isLt; omega⟩) = j} = k + 1 := by
        let emb : Fin q ↪ Fin n :=
          ⟨fun i : Fin q ↦ (⟨i.1, by omega⟩ : Fin n),
           fun a b h ↦ Fin.ext (congr_arg (Fin.val : Fin n → ℕ) h)⟩
        have hpart :
            ({j : Fin n |
              (if hi : j.1 < q then ⟨(p.1 ⟨j.1, hi⟩).1, by have := (p.1 ⟨j.1, hi⟩).isLt; omega⟩
               else ⟨q + (p.2 ⟨j.1 - q, by omega⟩).1,
                 by have := (p.2 ⟨j.1 - q, by omega⟩).isLt; omega⟩) = j} : Finset (Fin n)) =
            insert ⟨q, hq.2⟩ (({i : Fin q | p.1 i = i} : Finset (Fin q)).map emb) := by
          ext j
          simp only [mem_filter, mem_univ, true_and, mem_insert, Finset.mem_map]
          constructor
          · intro hj
            by_cases hlt : j.1 < q
            · simp only [hlt, ↓reduceDIte] at hj
              refine Or.inr ⟨⟨j.1, hlt⟩, Fin.ext ?_, rfl⟩
              have := congr_arg Fin.val hj
              dsimp only at this
              exact this
            · simp only [hlt, ↓reduceDIte] at hj
              have hp2j : p.2 ⟨j.1 - q, by omega⟩ = ⟨j.1 - q, by omega⟩ := by
                apply Fin.ext
                have hval : q + (p.2 ⟨j.1 - q, by omega⟩).1 = j.1 := congr_arg Fin.val hj
                dsimp only
                omega
              have h0 := hp2_no_pos ⟨j.1 - q, by omega⟩ hp2j
              dsimp only at h0
              have hj_ge : q ≤ j.1 := Nat.le_of_not_lt hlt
              exact Or.inl (Fin.ext (by dsimp only; omega))
          · rintro (rfl | ⟨i, hi, rfl⟩)
            · exact hfix_q
            · have hlt : (emb i).1 < q := i.isLt
              simp only [hlt, ↓reduceDIte]
              apply Fin.ext
              have hval := congr_arg Fin.val hi
              change (p.1 i).1 = i.1 at hval
              change (p.1 ⟨(emb i).1, hlt⟩).1 = (emb i).1
              have heq : (⟨(emb i).1, hlt⟩ : Fin q) = i := Fin.ext rfl
              rw [heq]
              exact hval
        have hnot : (⟨q, hq.2⟩ : Fin n) ∉ ({i : Fin q | p.1 i = i} : Finset (Fin q)).map emb := by
          intro hx
          rw [Finset.mem_map] at hx
          obtain ⟨x, _, hxq⟩ := hx
          have hxv := congr_arg (Fin.val : Fin n → ℕ) hxq
          change x.1 = q at hxv
          have := x.isLt
          omega
        rw [hpart, card_insert_of_notMem hnot, card_map]
        rw [numOrbits_eq_card_fix hp1_mono] at hp1_orb
        omega
      refine ⟨⟨mem_decOrderPres.mpr ⟨hmono_g, hle_g⟩, ?_⟩, ?_⟩
      · rw [numOrbits_eq_card_fix hmono_g, hfix_set]
      · have hne : ({j : Fin n |
            (if hi : j.1 < q then ⟨(p.1 ⟨j.1, hi⟩).1, by have := (p.1 ⟨j.1, hi⟩).isLt; omega⟩
             else ⟨q + (p.2 ⟨j.1 - q, by omega⟩).1,
               by have := (p.2 ⟨j.1 - q, by omega⟩).isLt; omega⟩) = j} : Finset (Fin n)).Nonempty :=
          card_pos.mp (by rw [hfix_set]; omega)
        have hmax_eq : ({j : Fin n |
            (if hi : j.1 < q then ⟨(p.1 ⟨j.1, hi⟩).1, by have := (p.1 ⟨j.1, hi⟩).isLt; omega⟩
             else ⟨q + (p.2 ⟨j.1 - q, by omega⟩).1,
               by have := (p.2 ⟨j.1 - q, by omega⟩).isLt; omega⟩) = j} : Finset (Fin n)).max' hne =
            ⟨q, hq.2⟩ := by
          apply le_antisymm
          · refine max'_le _ _ _ fun j hj ↦ ?_
            rw [mem_filter] at hj
            by_cases hlt : j.1 < q
            · exact Fin.mk_le_mk.mpr (by omega)
            · simp only [hlt, ↓reduceDIte] at hj
              have hp2j : p.2 ⟨j.1 - q, by omega⟩ = ⟨j.1 - q, by omega⟩ := by
                apply Fin.ext
                have hval : q + (p.2 ⟨j.1 - q, by omega⟩).1 = j.1 := congr_arg Fin.val hj.2
                dsimp only
                omega
              have h0 := hp2_no_pos ⟨j.1 - q, by omega⟩ hp2j
              dsimp only at h0
              have hj_ge : q ≤ j.1 := Nat.le_of_not_lt hlt
              exact Fin.mk_le_mk.mpr (by omega)
          · have hmem_q : (⟨q, hq.2⟩ : Fin n) ∈ ({j : Fin n |
                (if hi : j.1 < q then ⟨(p.1 ⟨j.1, hi⟩).1, by have := (p.1 ⟨j.1, hi⟩).isLt; omega⟩
                 else ⟨q + (p.2 ⟨j.1 - q, by omega⟩).1,
                   by have := (p.2 ⟨j.1 - q, by omega⟩).isLt; omega⟩) = j} : Finset (Fin n)) :=
              mem_filter.mpr ⟨mem_univ _, hfix_q⟩
            exact le_max' _ (⟨q, hq.2⟩ : Fin n) hmem_q
        dsimp only [lastF]
        simp only [hne, ↓reduceDIte]
        exact congr_arg Fin.val hmax_eq
    · simp only [mem_coe, mem_filter] at hf
      obtain ⟨hf_dec, _⟩ := hf.1
      obtain ⟨hf_mono, hf_le⟩ := mem_decOrderPres.mp hf_dec
      have hne : ({j : Fin n | f j = j} : Finset (Fin n)).Nonempty := by
        rw [numOrbits_eq_card_fix hf_mono] at hf
        exact card_pos.mp (by omega)
      have hq_fix : f ⟨q, hq.2⟩ = ⟨q, hq.2⟩ := by
        have hmax := max'_mem ({j : Fin n | f j = j} : Finset (Fin n)) hne
        have hval : ({j : Fin n | f j = j} : Finset (Fin n)).max' hne = ⟨q, hq.2⟩ := by
          apply Fin.ext
          have h2 := hf.2
          dsimp only [lastF] at h2
          simp only [hne, ↓reduceDIte] at h2
          exact h2
        rw [← hval]
        exact (mem_filter.mp hmax).2
      funext i
      dsimp only
      by_cases hi : i.1 < q
      · simp only [hi, ↓reduceDIte]
        have h1 : (f ⟨i.1, by omega⟩).1 < q :=
          lt_of_le_of_lt (Fin.le_def.mp (hf_le ⟨i.1, by omega⟩)) hi
        simp only [h1, ↓reduceDIte]
      · simp only [hi, ↓reduceDIte]
        have hi_eq : (⟨q + (i.1 - q), by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
        have hle := hf_mono (show (⟨q, hq.2⟩ : Fin n) ≤ i from
          Fin.mk_le_mk.mpr (Nat.le_of_not_lt hi))
        rw [hq_fix] at hle
        have hge : q ≤ (f ⟨q + (i.1 - q), by omega⟩).1 ∧
            (f ⟨q + (i.1 - q), by omega⟩).1 < n := by
          rw [hi_eq]
          exact ⟨Fin.le_def.mp hle, (f i).isLt⟩
        simp only [hge, and_self, ↓reduceDIte]
        have hval : (f ⟨q + (i.1 - q), by omega⟩).1 = (f i).1 :=
          congr_arg Fin.val (congr_arg f hi_eq)
        exact Fin.ext (by dsimp only; omega)
    · simp only [mem_coe, mem_product, mem_filter] at hp
      obtain ⟨⟨hp1_dec, _⟩, ⟨hp2_dec, _⟩⟩ := hp
      ext1 <;> funext i <;> dsimp only
      · simp only [i.isLt, ↓reduceDIte]
        have hlt : (p.1 i).1 < q := (p.1 i).isLt
        simp [hlt]
      · have hnot : ¬ (q + i.1 < q) := by omega
        simp only [hnot, ↓reduceDIte, show q + i.1 - q = i.1 by omega, Fin.eta]
        have hge : q ≤ q + (p.2 i).1 ∧ q + (p.2 i).1 < n :=
          ⟨by omega, by have := (p.2 i).isLt; omega⟩
        simp [hge]

/-- **Lemma 3.4 (explicit formula).** For `1 ≤ k ≤ n`,
`N_C(n, k) = k / (2n - k) * C(2n - k, n)`. -/
theorem lemma_3_4_formula (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (#{f ∈ decOrderPres n | numOrbits f = k} : ℚ) =
      (k : ℚ) / (2 * n - k) * ((2 * n - k).choose n : ℚ) := by
  rw [card_decOrderPres_numOrbits n k hk hkn]
  have hmul := congr_arg (Nat.cast (R := ℚ)) (mul_catalanConv k (n - k) hk)
  have h2n : 2 * (n - k) + k = 2 * n - k := by omega
  have hch : (2 * n - k).choose (n - k) = (2 * n - k).choose n := by
    rw [show 2 * n - k = n + (n - k) by omega, Nat.choose_symm_add]
  rw [h2n, hch] at hmul
  rw [Nat.cast_mul, Nat.cast_sub (by omega : k ≤ 2 * n), Nat.cast_mul] at hmul
  have hden : (2 * (n : ℝ) - k) ≠ 0 := by
    have : (k : ℚ) ≤ n := by exact_mod_cast hkn
    have : (1 : ℚ) ≤ k := by exact_mod_cast hk
    exact_mod_cast (by
      have hk_q : (k : ℚ) ≤ n := by exact_mod_cast hkn
      have hk1_q : (1 : ℚ) ≤ k := by exact_mod_cast hk
      linarith : (2 * (n : ℚ) - k) ≠ 0)
  have hden_q : (2 * (n : ℚ) - k) ≠ 0 := by
    have : (k : ℚ) ≤ n := by exact_mod_cast hkn
    have : (1 : ℚ) ≤ k := by exact_mod_cast hk
    linarith
  field_simp [hden_q]
  push_cast at hmul
  linarith

/-- **Lemma 3.4 (recurrence (3.5)).** For `1 ≤ k ≤ n`,
`N_C(n + 1, k) = N_C(n, k - 1) + N_C(n + 1, k + 1)`. -/
theorem lemma_3_4_recurrence (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    #{f ∈ decOrderPres (n + 1) | numOrbits f = k} =
      #{f ∈ decOrderPres n | numOrbits f = k - 1} +
        #{f ∈ decOrderPres (n + 1) | numOrbits f = k + 1} := by
  rw [card_decOrderPres_numOrbits (n + 1) k hk (by omega),
    card_decOrderPres_numOrbits (n + 1) (k + 1) (by omega) (by omega)]
  by_cases hk1 : k = 1
  · subst hk1
    have h0 : #{f ∈ decOrderPres n | numOrbits f = 0} = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro f hf
      rw [mem_filter] at hf
      have hf_mono := (mem_decOrderPres.mp hf.1).1
      rw [numOrbits_eq_card_fix hf_mono] at hf
      have hf0 : f ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
        Fin.ext (Nat.le_zero.mp (Fin.le_def.mp ((mem_decOrderPres.mp hf.1).2 ⟨0, by omega⟩)))
      have hpos : 0 < #{i : Fin n | f i = i} :=
        card_pos.mpr ⟨⟨0, by omega⟩, mem_filter.mpr ⟨mem_univ _, hf0⟩⟩
      omega
    have h2 : catalanConv 2 (n - 1) = catalan n := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, catalanConv_add 1 1 (n - 1)]
      simp only [catalanConv_one]
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
      rw [hm, show m + 1 - 1 = m by omega, catalan_succ',
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦ catalan x * catalan y) m]
    rw [Nat.sub_self, h0, zero_add, show n + 1 - 1 = n by omega, show n + 1 - 2 = n - 1 by omega,
      catalanConv_one, h2]
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ k)
    rw [show r + 2 - 1 = r + 1 by omega,
      card_decOrderPres_numOrbits n (r + 1) (by omega) (by omega)]
    rw [show n + 1 - (r + 2) = (n - (r + 1)) by omega,
      show n + 1 - (r + 3) = n - (r + 2) by omega]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (by omega : r + 2 ≤ n)
    have hm1 : n - (r + 1) = m + 1 := by omega
    have hm2 : n - (r + 2) = m := by omega
    rw [hm1, hm2]
    exact catalanConv_succ_succ r m

/-! ### Theorem 3.8: Distribution and moments on `𝒞_n` -/

/-- Exact probability `p_C(n, k) = N_C(n, k) / |𝒞_n|` for `𝒞_n`. -/
noncomputable def probDecOrbits (n k : ℕ) : ℝ :=
  (#{f ∈ decOrderPres n | numOrbits f = k} : ℝ) / (#(decOrderPres n) : ℝ)

/-- **Theorem 3.8 (formula (3.9)).** For `1 ≤ k ≤ n`,
`p_C(n, k) = k (n + 1) C(2n - k, n) / ((2n - k) C(2n, n))`. -/
theorem theorem_3_8_formula (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    probDecOrbits n k =
      (k : ℝ) * (n + 1) * ((2 * n - k).choose n : ℝ) /
        ((2 * n - k : ℝ) * ((2 * n).choose n : ℝ)) := by
  unfold probDecOrbits
  have hnum : (#{f ∈ decOrderPres n | numOrbits f = k} : ℝ) =
      (k : ℝ) / (2 * n - k) * ((2 * n - k).choose n : ℝ) := by
    have := congr_arg (fun q : ℚ ↦ (q : ℝ)) (lemma_3_4_formula n k hk hkn)
    push_cast at this
    exact this
  have hden : (#(decOrderPres n) : ℝ) = ((2 * n).choose n : ℝ) / (n + 1) := by
    rw [theorem_3_1]
    have hmul : (n + 1) * catalan n = (2 * n).choose n := by
      rw [catalan_eq_centralBinom_div, Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom n),
        Nat.centralBinom_eq_two_mul_choose]
    have hmul_r : ((n : ℝ) + 1) * (catalan n : ℝ) = ((2 * n).choose n : ℝ) := by
      exact_mod_cast hmul
    rw [eq_div_iff (by positivity), mul_comm, hmul_r]
  rw [hnum, hden]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2nk : (2 * (n : ℝ) - k) ≠ 0 := by
    have : (k : ℝ) ≤ n := by exact_mod_cast hkn
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hch : ((2 * n).choose n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  field_simp [hn1, h2nk, hch]

private theorem factorial_eq_prod_mul (m j : ℕ) (hjm : j ≤ m) :
    (m.factorial : ℝ) =
      (∏ i ∈ range j, ((m - i : ℕ) : ℝ)) * ((m - j).factorial : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [prod_range_succ, mul_assoc, ← Nat.cast_mul,
      show (m - j) * (m - (j + 1)).factorial = (m - j).factorial by
        rw [show m - j = (m - (j + 1)) + 1 by omega, Nat.factorial_succ]]
    exact ih (by omega)

private theorem probDecOrbits_ratio_prod (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    probDecOrbits n k =
      (k : ℝ) * ((n + 1 : ℝ) / (2 * n - k)) *
        ((∏ i ∈ range k, ((n - i : ℕ) : ℝ)) / (∏ i ∈ range k, ((2 * n - i : ℕ) : ℝ))) := by
  rw [theorem_3_8_formula n k hk hkn]
  have hch1 : ((2 * n - k).choose n : ℝ) * (n.factorial : ℝ) * ((n - k).factorial : ℝ) =
      ((2 * n - k).factorial : ℝ) := by
    have hch := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n - k)
    rw [show 2 * n - k - n = n - k by omega] at hch
    exact_mod_cast hch
  have hch2 : ((2 * n).choose n : ℝ) * (n.factorial : ℝ) * (n.factorial : ℝ) =
      ((2 * n).factorial : ℝ) := by
    have hch := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
    rw [show 2 * n - n = n by omega] at hch
    exact_mod_cast hch
  have hfac1 := factorial_eq_prod_mul n k hkn
  have hfac2 := factorial_eq_prod_mul (2 * n) k (by omega)
  rw [show 2 * n - k = 2 * n - k from rfl] at hfac2
  have hnz1 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnz2 : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnz3 : ((2 * n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnz4 : ((2 * n).choose n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hnz5 : (2 * (n : ℝ) - k) ≠ 0 := by
    have : (k : ℝ) ≤ n := by exact_mod_cast hkn
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hnz6 : (∏ i ∈ range k, ((2 * n - i : ℕ) : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i hi ↦ by
      rw [mem_range] at hi
      exact Nat.cast_ne_zero.mpr (by omega)
  have hr1 : ((2 * n - k).choose n : ℝ) =
      ((2 * n - k).factorial : ℝ) / ((n.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
    rw [eq_div_iff (mul_ne_zero hnz1 hnz2)]
    linarith [hch1]
  have hr2 : ((2 * n).choose n : ℝ) =
      ((2 * n).factorial : ℝ) / ((n.factorial : ℝ) * (n.factorial : ℝ)) := by
    rw [eq_div_iff (mul_ne_zero hnz1 hnz1)]
    linarith [hch2]
  rw [hr1, hr2]
  rw [show ((2 * n - k).factorial : ℝ) = ((2 * n - k).factorial : ℝ) from rfl]
  have hfac1' : (n.factorial : ℝ) / ((n - k).factorial : ℝ) =
      ∏ i ∈ range k, ((n - i : ℕ) : ℝ) := by
    rw [hfac1, mul_div_cancel_right₀ _ hnz2]
  have hfac2' : ((2 * n).factorial : ℝ) / ((2 * n - k).factorial : ℝ) =
      ∏ i ∈ range k, ((2 * n - i : ℕ) : ℝ) := by
    rw [hfac2, mul_div_cancel_right₀ _ hnz3]
  calc (k : ℝ) * (n + 1) *
        (((2 * n - k).factorial : ℝ) / ((n.factorial : ℝ) * ((n - k).factorial : ℝ))) /
        ((2 * n - k : ℝ) * (((2 * n).factorial : ℝ) / ((n.factorial : ℝ) * (n.factorial : ℝ))))
      = (k : ℝ) * ((n + 1 : ℝ) / (2 * n - k)) *
          ((n.factorial : ℝ) / ((n - k).factorial : ℝ) /
            (((2 * n).factorial : ℝ) / ((2 * n - k).factorial : ℝ))) := by
        field_simp [hnz1, hnz2, hnz3, hnz5]
    _ = (k : ℝ) * ((n + 1 : ℝ) / (2 * n - k)) *
          ((∏ i ∈ range k, ((n - i : ℕ) : ℝ)) / (∏ i ∈ range k, ((2 * n - i : ℕ) : ℝ))) := by
        rw [hfac1', hfac2']

private theorem probDecOrbits_le_bound (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    probDecOrbits n k ≤ 2 * (k : ℝ) / (2 : ℝ) ^ k := by
  rw [probDecOrbits_ratio_prod n k hk hkn]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h2nk : (n : ℝ) ≤ 2 * n - k := by
    have : (k : ℝ) ≤ n := by exact_mod_cast hkn
    linarith
  have h1 : (n + 1 : ℝ) / (2 * n - k) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    linarith
  have hprod : (∏ i ∈ range k, ((n - i : ℕ) : ℝ)) /
      (∏ i ∈ range k, ((2 * n - i : ℕ) : ℝ)) ≤ 1 / (2 : ℝ) ^ k := by
    rw [← prod_div_distrib]
    have hpow : 1 / (2 : ℝ) ^ k = ∏ _i ∈ range k, (1 / 2 : ℝ) := by simp
    rw [hpow]
    have hle : ∀ i ∈ range k, ((n - i : ℕ) : ℝ) / ((2 * n - i : ℕ) : ℝ) ≤ 1 / 2 := by
      intro i hi
      rw [mem_range] at hi
      rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < 2 * n - i)) (by norm_num)]
      rw [Nat.cast_sub (by omega : i ≤ n), Nat.cast_sub (by omega : i ≤ 2 * n)]
      push_cast
      linarith [show (i : ℝ) ≤ n by exact_mod_cast (by omega : i ≤ n)]
    have hprod_aux : ∀ m ≤ k,
        (∏ i ∈ range m, ((n - i : ℕ) : ℝ) / ((2 * n - i : ℕ) : ℝ)) ≤
          ∏ _i ∈ range m, (1 / 2 : ℝ) := by
      intro m hmk
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [prod_range_succ, prod_range_succ]
        exact mul_le_mul (ihm (by omega)) (hle m (mem_range.mpr hmk))
          (by positivity) (by positivity)
    exact hprod_aux k le_rfl
  have hprod_nonneg : 0 ≤ (∏ i ∈ range k, ((n - i : ℕ) : ℝ)) /
      (∏ i ∈ range k, ((2 * n - i : ℕ) : ℝ)) := by positivity
  calc (k : ℝ) * ((n + 1 : ℝ) / (2 * n - k)) *
        ((∏ i ∈ range k, ((n - i : ℕ) : ℝ)) / (∏ i ∈ range k, ((2 * n - i : ℕ) : ℝ)))
      ≤ (k : ℝ) * 2 * (1 / (2 : ℝ) ^ k) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) hprod hprod_nonneg (by positivity)
    _ = 2 * (k : ℝ) / (2 : ℝ) ^ k := by ring

private theorem tendsto_range_prod_s3 {k : ℕ} {f : ℕ → ℕ → ℝ} {L : ℕ → ℝ}
    (hf : ∀ i < k, Tendsto (fun n ↦ f i n) atTop (𝓝 (L i))) :
    Tendsto (fun n ↦ ∏ i ∈ range k, f i n) atTop (𝓝 (∏ i ∈ range k, L i)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [prod_range_succ]
    exact (ih fun i hi ↦ hf i (Nat.lt_succ_of_lt hi)).mul (hf k (Nat.lt_succ_self k))

private theorem tendsto_range_sum_s3 {k : ℕ} {f : ℕ → ℕ → ℝ} {L : ℕ → ℝ}
    (hf : ∀ i < k, Tendsto (fun n ↦ f i n) atTop (𝓝 (L i))) :
    Tendsto (fun n ↦ ∑ i ∈ range k, f i n) atTop (𝓝 (∑ i ∈ range k, L i)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [sum_range_succ]
    exact (ih fun i hi ↦ hf i (Nat.lt_succ_of_lt hi)).add (hf k (Nat.lt_succ_self k))

/-- **Theorem 3.8 (limiting distribution).** For every `k ≥ 1`,
`p_C(n, k) → k / 2^{k + 1}` as `n → ∞`. -/
theorem theorem_3_8_tendsto (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ probDecOrbits n k) atTop (𝓝 ((k : ℝ) / 2 ^ (k + 1))) := by
  have hform : ∀ᶠ n : ℕ in atTop,
      probDecOrbits n k =
        (k : ℝ) * ((1 + 1 / (n : ℝ)) / (2 - k / (n : ℝ))) *
          ((∏ i ∈ range k, (1 - (i : ℝ) / n)) / (∏ i ∈ range k, (2 - (i : ℝ) / n))) := by
    filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    rw [probDecOrbits_ratio_prod n k hk (by omega)]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : (n + 1 : ℝ) / (2 * n - k) = (1 + 1 / (n : ℝ)) / (2 - k / (n : ℝ)) := by
      have h2nk : (2 * (n : ℝ) - k) ≠ 0 := by
        have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hn
        linarith
      have h2nk' : (2 - (k : ℝ) / n) ≠ 0 := by
        rw [sub_ne_zero]
        have : (k : ℝ) / n ≤ 1 := by
          rw [div_le_one (by exact_mod_cast (by omega : 0 < n))]
          exact_mod_cast (by omega : k ≤ n)
        linarith
      field_simp [hn0, h2nk, h2nk']
    have hA : (∏ i ∈ range k, ((n - i : ℕ) : ℝ)) =
        (n : ℝ) ^ k * ∏ i ∈ range k, (1 - (i : ℝ) / n) := by
      have hpow : (n : ℝ) ^ k = ∏ _i ∈ range k, (n : ℝ) := by simp
      rw [hpow, ← prod_mul_distrib]
      refine prod_congr rfl fun i hi ↦ ?_
      rw [mem_range] at hi
      rw [Nat.cast_sub (by omega)]
      field_simp [hn0]
    have hB : (∏ i ∈ range k, ((2 * n - i : ℕ) : ℝ)) =
        (n : ℝ) ^ k * ∏ i ∈ range k, (2 - (i : ℝ) / n) := by
      have hpow : (n : ℝ) ^ k = ∏ _i ∈ range k, (n : ℝ) := by simp
      rw [hpow, ← prod_mul_distrib]
      refine prod_congr rfl fun i hi ↦ ?_
      rw [mem_range] at hi
      rw [Nat.cast_sub (by omega)]
      push_cast
      field_simp [hn0]
    rw [h1, hA, hB, mul_div_mul_left _ _ (pow_ne_zero _ hn0)]
  have hlim1 : Tendsto (fun n : ℕ ↦ (1 + 1 / (n : ℝ)) / (2 - k / (n : ℝ))) atTop (𝓝 (1 / 2)) := by
    have hnum : Tendsto (fun n : ℕ ↦ 1 + 1 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have hden : Tendsto (fun n : ℕ ↦ 2 - (k : ℝ) / (n : ℝ)) atTop (𝓝 (2 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have hdiv := hnum.div hden (by norm_num)
    rw [add_zero, sub_zero] at hdiv
    exact hdiv
  have hlimA : Tendsto (fun n : ℕ ↦ ∏ i ∈ range k, (1 - (i : ℝ) / n)) atTop (𝓝 1) := by
    have h := tendsto_range_prod_s3 (k := k) (f := fun i n ↦ 1 - (i : ℝ) / n) (L := fun _ ↦ 1)
      fun i _ ↦ by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    simpa [prod_const, card_range] using h
  have hlimB : Tendsto (fun n : ℕ ↦ ∏ i ∈ range k, (2 - (i : ℝ) / n)) atTop (𝓝 ((2 : ℝ) ^ k)) := by
    have h := tendsto_range_prod_s3 (k := k) (f := fun i n ↦ 2 - (i : ℝ) / n) (L := fun _ ↦ 2)
      fun i _ ↦ by
        simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    simpa [prod_const, card_range] using h
  have hlim_all : Tendsto (fun n : ℕ ↦
      (k : ℝ) * ((1 + 1 / (n : ℝ)) / (2 - k / (n : ℝ))) *
        ((∏ i ∈ range k, (1 - (i : ℝ) / n)) / (∏ i ∈ range k, (2 - (i : ℝ) / n))))
      atTop (𝓝 ((k : ℝ) * (1 / 2) * (1 / (2 : ℝ) ^ k))) :=
    (tendsto_const_nhds.mul hlim1).mul (hlimA.div hlimB (pow_ne_zero _ two_ne_zero))
  have hval : (k : ℝ) * (1 / 2) * (1 / (2 : ℝ) ^ k) = (k : ℝ) / 2 ^ (k + 1) := by
    rw [pow_succ']
    ring
  rw [hval] at hlim_all
  exact hlim_all.congr' (hform.mono fun _ h ↦ h.symm)

private theorem summable_pow_div_two_pow (r : ℕ) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ r / (2 : ℝ) ^ (k + 1)) := by
  have h : Summable (fun k : ℕ ↦ (k : ℝ) ^ r * (1 / 2 : ℝ) ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one r (by norm_num)
  have hshift := (summable_nat_add_iff 1).mpr h
  refine hshift.congr fun k ↦ ?_
  rw [one_div_pow, mul_one_div]

/-- **Theorem 3.8 (moments).** For every `r : ℕ`, the `r`th moment of `numOrbits` on `𝒞_n`
converges to the `r`th moment `∑_{k ≥ 1} k^{r+1} / 2^{k+1}` of the limiting distribution. -/
theorem theorem_3_8_moments (r : ℕ) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, (k : ℝ) ^ r * probDecOrbits n k) atTop
      (𝓝 (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (r + 1) / (2 : ℝ) ^ (k + 2))) := by
  let g : ℕ → ℝ := fun k ↦ 2 * ((k + 1 : ℕ) : ℝ) ^ (r + 1) / (2 : ℝ) ^ (k + 1)
  have hg_sum : Summable g := by
    have := (summable_pow_div_two_pow (r + 1)).mul_left 2
    refine this.congr fun k ↦ ?_
    dsimp only [g]
    ring
  let L : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ) ^ (r + 1) / (2 : ℝ) ^ (k + 2)
  have hL_sum : Summable L := by
    have := (summable_pow_div_two_pow (r + 1)).mul_left (1 / 2 : ℝ)
    refine this.congr fun k ↦ ?_
    dsimp only [L]
    rw [pow_succ]
    ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M1, hM1⟩ := Metric.tendsto_atTop.mp hg_sum.hasSum.tendsto_sum_nat (ε / 4) (by positivity)
  obtain ⟨M2, hM2⟩ := Metric.tendsto_atTop.mp hL_sum.hasSum.tendsto_sum_nat (ε / 4) (by positivity)
  let M := max M1 M2
  have htail_g : ∑' k : ℕ, g (k + M) < ε / 2 := by
    have hsum_split := (hg_sum.sum_add_tsum_nat_add M).symm
    have htsum_eq : ∑' k : ℕ, g (k + M) = (∑' k : ℕ, g k) - ∑ k ∈ range M, g k := by linarith
    have h1 := hM1 M (le_max_left M1 M2)
    rw [Real.dist_eq, abs_lt] at h1
    linarith
  have htail_L : ∑' k : ℕ, L (k + M) < ε / 4 := by
    have hsum_split := (hL_sum.sum_add_tsum_nat_add M).symm
    have htsum_eq : ∑' k : ℕ, L (k + M) = (∑' k : ℕ, L k) - ∑ k ∈ range M, L k := by linarith
    have h2 := hM2 M (le_max_right M1 M2)
    rw [Real.dist_eq, abs_lt] at h2
    linarith
  have hL_split : (∑' k : ℕ, L k) = (∑ k ∈ range M, L k) + ∑' k : ℕ, L (k + M) :=
    (hL_sum.sum_add_tsum_nat_add M).symm
  have hfin : Tendsto
      (fun n : ℕ ↦ ∑ k ∈ range M, ((k + 1 : ℕ) : ℝ) ^ r * probDecOrbits n (k + 1))
      atTop (𝓝 (∑ k ∈ range M, L k)) := by
    refine tendsto_range_sum_s3 fun k _ ↦ ?_
    have hlim := (tendsto_const_nhds (x := ((k + 1 : ℕ) : ℝ) ^ r)).mul
      (theorem_3_8_tendsto (k + 1) (Nat.succ_pos k))
    refine hlim.congr' (Eventually.of_forall fun n ↦ rfl) |>.trans ?_
    have : ((k + 1 : ℕ) : ℝ) ^ r * (((k + 1 : ℕ) : ℝ) / 2 ^ (k + 1 + 1)) = L k := by
      dsimp only [L]
      rw [pow_succ']
      ring
    rw [this]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hfin (ε / 4) (by positivity)
  refine ⟨max N M, fun n hn ↦ ?_⟩
  have hNn : N ≤ n := le_trans (le_max_left N M) hn
  have hMn : M ≤ n := le_trans (le_max_right N M) hn
  have hsum_shift : ∑ k ∈ Icc 1 n, (k : ℝ) ^ r * probDecOrbits n k =
      ∑ k ∈ range n, ((k + 1 : ℕ) : ℝ) ^ r * probDecOrbits n (k + 1) := by
    refine sum_nbij' (fun k ↦ k - 1) (fun j ↦ j + 1)
      (fun k hk ↦ by rw [mem_Icc] at hk; rw [mem_range]; omega)
      (fun j hj ↦ by rw [mem_range] at hj; rw [mem_Icc]; omega)
      (fun k hk ↦ by rw [mem_Icc] at hk; omega)
      (fun j _ ↦ by omega)
      (fun k hk ↦ by rw [mem_Icc] at hk; rw [show k - 1 + 1 = k by omega])
  have hsplit_n : ∑ k ∈ range n, ((k + 1 : ℕ) : ℝ) ^ r * probDecOrbits n (k + 1) =
      (∑ k ∈ range M, ((k + 1 : ℕ) : ℝ) ^ r * probDecOrbits n (k + 1)) +
        ∑ k ∈ Ico M n, ((k + 1 : ℕ) : ℝ) ^ r * probDecOrbits n (k + 1) :=
    (sum_range_add_sum_Ico _ hMn).symm
  have htail_nonneg :
      0 ≤ ∑ k ∈ Ico M n, ((k + 1 : ℕ) : ℝ) ^ r * probDecOrbits n (k + 1) :=
    sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (by unfold probDecOrbits; positivity)
  have htail_le_g :
      ∑ k ∈ Ico M n, ((k + 1 : ℕ) : ℝ) ^ r * probDecOrbits n (k + 1) ≤ ∑' k : ℕ, g (k + M) := by
    have hle1 : ∑ k ∈ Ico M n, ((k + 1 : ℕ) : ℝ) ^ r * probDecOrbits n (k + 1) ≤
        ∑ k ∈ Ico M n, g k := by
      refine sum_le_sum fun k hk ↦ ?_
      rw [mem_Ico] at hk
      have hb := probDecOrbits_le_bound n (k + 1) (Nat.succ_pos k) hk.2
      calc ((k + 1 : ℕ) : ℝ) ^ r * probDecOrbits n (k + 1)
          ≤ ((k + 1 : ℕ) : ℝ) ^ r * (2 * ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = g k := by dsimp only [g]; rw [pow_succ']; ring
    have hle2 : ∑ k ∈ Ico M n, g k = ∑ k ∈ range (n - M), g (k + M) := by
      refine sum_nbij' (fun k ↦ k - M) (fun j ↦ j + M)
        (fun k hk ↦ by rw [mem_Ico] at hk; rw [mem_range]; omega)
        (fun j hj ↦ by rw [mem_range] at hj; rw [mem_Ico]; omega)
        (fun k hk ↦ by rw [mem_Ico] at hk; omega)
        (fun j _ ↦ by omega)
        (fun k hk ↦ by rw [mem_Ico] at hk; rw [show k - M + M = k by omega])
    rw [hle2] at hle1
    have hg_shift : Summable (fun k : ℕ ↦ g (k + M)) :=
      (summable_nat_add_iff M).mpr hg_sum
    exact hle1.trans (hg_shift.sum_le_tsum (range (n - M)) fun k _ ↦ by dsimp only [g]; positivity)
  have hL_nonneg : 0 ≤ ∑' k : ℕ, L (k + M) :=
    tsum_nonneg fun k ↦ by dsimp only [L]; positivity
  have hNn' := hN n hNn
  rw [Real.dist_eq, abs_lt] at hNn'
  rw [Real.dist_eq, hsum_shift, hsplit_n, hL_split, abs_lt]
  constructor <;> linarith

private theorem tsum_limit_moments :
    (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 2) = 1) ∧
    (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (k + 2) = 3) ∧
    (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ (k + 2) = 13) := by
  have hs : ∀ m : ℕ, Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ m / (2 : ℝ) ^ (k + 2)) := fun m ↦ by
    have := (summable_pow_div_two_pow m).mul_left (1 / 2 : ℝ)
    refine this.congr fun k ↦ ?_
    rw [pow_succ]
    ring
  have hrec : ∀ m : ℕ,
      2 * (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ m / (2 : ℝ) ^ (k + 2)) =
        1 / 2 + ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ m / (2 : ℝ) ^ (k + 2) := by
    intro m
    have hsplit : (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ m / (2 : ℝ) ^ (k + 2)) =
        1 / 4 + (1 / 2) * ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ m / (2 : ℝ) ^ (k + 2) := by
      have h0 : ((0 + 1 : ℕ) : ℝ) ^ m / (2 : ℝ) ^ (0 + 2) = 1 / 4 := by norm_num
      have htail : (∑' k : ℕ, ((k + 1 + 1 : ℕ) : ℝ) ^ m / (2 : ℝ) ^ ((k + 1) + 2)) =
          (1 / 2) * ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ m / (2 : ℝ) ^ (k + 2) := by
        rw [← tsum_mul_left]
        congr 1
        ext k
        rw [show (k + 1) + 2 = (k + 2) + 1 by omega, pow_succ]
        ring
      have hts := (hs m).tsum_eq_zero_add
      simp only [Nat.add_assoc] at hts htail
      rw [h0, htail] at hts
      linarith
    linarith
  have hs1 : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 2)) := by
    simpa only [pow_one] using hs 1
  have hs0 : Summable (fun k : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (k + 2)) := by
    simpa only [pow_zero, Nat.cast_one] using hs 0
  have hS0 : ∑' k : ℕ, (1 : ℝ) / (2 : ℝ) ^ (k + 2) = 1 / 2 := by
    have h := hrec 0
    simp only [pow_zero] at h
    linarith
  have hS1 : ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 2) = 1 := by
    have h := hrec 1
    simp only [pow_one] at h
    have hfun : (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 2)) =
        (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 2) +
          (1 : ℝ) / (2 : ℝ) ^ (k + 2)) := funext fun k ↦ by push_cast; ring
    have heq : (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 2)) =
        (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 2)) +
          ∑' k : ℕ, (1 : ℝ) / (2 : ℝ) ^ (k + 2) := by
      rw [hfun, hs1.tsum_add hs0]
    linarith
  have hS2 : ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (k + 2) = 3 := by
    have h := hrec 2
    have h21 : Summable (fun k : ℕ ↦ 2 * (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 2))) :=
      hs1.mul_left 2
    have h12 : Summable (fun k : ℕ ↦
        ((k + 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (k + 2) +
          2 * (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 2))) := (hs 2).add h21
    have hfun : (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (k + 2)) =
        (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (k + 2) +
          2 * (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 2))) +
          (1 : ℝ) / (2 : ℝ) ^ (k + 2)) := funext fun k ↦ by push_cast; ring
    have heq : (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (k + 2)) =
        (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (k + 2)) +
          2 * (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 2)) +
          ∑' k : ℕ, (1 : ℝ) / (2 : ℝ) ^ (k + 2) := by
      rw [hfun, h12.tsum_add hs0, (hs 2).tsum_add h21, tsum_mul_left]
    linarith
  have hS3 : ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ (k + 2) = 13 := by
    have h := hrec 3
    have h32 : Summable (fun k : ℕ ↦ 3 * (((k + 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (k + 2))) :=
      (hs 2).mul_left 3
    have h31 : Summable (fun k : ℕ ↦ 3 * (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 2))) :=
      hs1.mul_left 3
    have ha : Summable (fun k : ℕ ↦
        ((k + 1 : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ (k + 2) +
          3 * (((k + 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (k + 2))) := (hs 3).add h32
    have hb := ha.add h31
    have hfun : (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ (k + 2)) =
        (fun k : ℕ ↦ (((((k + 1 : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ (k + 2) +
          3 * (((k + 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (k + 2))) +
          3 * (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 2))) +
          (1 : ℝ) / (2 : ℝ) ^ (k + 2))) := funext fun k ↦ by push_cast; ring
    have heq : (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ (k + 2)) =
        (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ (k + 2)) +
          3 * (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (k + 2)) +
          3 * (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 2)) +
          ∑' k : ℕ, (1 : ℝ) / (2 : ℝ) ^ (k + 2) := by
      rw [hfun, hb.tsum_add hs0, ha.tsum_add h31, (hs 3).tsum_add h32]
      simp only [tsum_mul_left]
    linarith
  exact ⟨hS1, hS2, hS3⟩

/-- **Theorem 3.8 (limiting mean and variance).** The limiting distribution `p_k = k / 2^{k+1}`
has mean `3`, second moment `13`, variance `4`, and standard deviation `2`. -/
theorem theorem_3_8_mean_variance :
    (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 2))) = 3 ∧
    (∑' k : ℕ, (((k + 1 : ℕ) : ℝ) - 3) ^ 2 * (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 2))) = 4 := by
  obtain ⟨hS1, hS2, hS3⟩ := tsum_limit_moments
  refine ⟨?_, ?_⟩
  · rw [← hS2]
    congr 1
    ext k
    ring
  · have hs : ∀ m : ℕ,
        Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ m / (2 : ℝ) ^ (k + 2)) := fun m ↦ by
      have := (summable_pow_div_two_pow m).mul_left (1 / 2 : ℝ)
      refine this.congr fun k ↦ ?_
      rw [pow_succ]
      ring
    have hs1 : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 2)) := by
      simpa only [pow_one] using hs 1
    have h1 : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ (k + 2) -
        6 * (((k + 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (k + 2))) := (hs 3).sub ((hs 2).mul_left 6)
    have h2 : Summable (fun k : ℕ ↦ 9 * (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 2))) :=
      hs1.mul_left 9
    have hfun : (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) - 3) ^ 2 *
          (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 2))) =
        (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ (k + 2) -
          6 * (((k + 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (k + 2))) +
          9 * (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 2))) := funext fun k ↦ by ring
    have heq : (∑' k : ℕ, (((k + 1 : ℕ) : ℝ) - 3) ^ 2 *
          (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 2))) =
        (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ (k + 2)) -
          6 * (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (k + 2)) +
          9 * (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 2)) := by
      rw [hfun, h1.tsum_add h2, (hs 3).tsum_sub ((hs 2).mul_left 6), tsum_mul_left, tsum_mul_left]
    rw [heq, hS3, hS2, hS1]
    norm_num

/-- **Theorem 3.8 (bimodality of the limiting distribution).** For `p_k = k / 2^{k+1}`,
`p_1 = p_2 = 1 / 4`, and `p_{k + 1} < p_k` for all `k ≥ 2`. -/
theorem theorem_3_8_lim_mode :
    ((1 : ℝ) / 2 ^ 2 = (2 : ℝ) / 2 ^ 3) ∧
    ∀ k : ℕ, 2 ≤ k → ((k + 1 : ℝ) / 2 ^ (k + 2) < (k : ℝ) / 2 ^ (k + 1)) := by
  refine ⟨by norm_num, fun k hk ↦ ?_⟩
  rw [pow_succ, div_lt_div_iff₀ (by positivity) (by positivity)]
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  nlinarith

/-! ### Lemma 3.11: Comparison of `p_C(n, k)` with `k / 2^{k+1}` -/

private theorem probDecOrbits_one (n : ℕ) (hn : 1 ≤ n) :
    probDecOrbits n 1 = ((n : ℝ) + 1) / (2 * (2 * n - 1)) := by
  unfold probDecOrbits
  have h := congr_arg (fun q : ℚ ↦ (q : ℝ)) (prop_3_2 n hn)
  push_cast at h
  exact h

private theorem probDecOrbits_two (n : ℕ) (hn : 2 ≤ n) :
    probDecOrbits n 2 = ((n : ℝ) + 1) / (2 * (2 * n - 1)) := by
  rw [probDecOrbits_ratio_prod n 2 (by omega) hn]
  have h1 : (∏ i ∈ range 2, ((n - i : ℕ) : ℝ)) = (n : ℝ) * (n - 1) := by
    rw [prod_range_succ, prod_range_one, tsub_zero, Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast; rfl
  have h2 : (∏ i ∈ range 2, ((2 * n - i : ℕ) : ℝ)) = (2 * (n : ℝ)) * (2 * n - 1) := by
    rw [prod_range_succ, prod_range_one, tsub_zero, Nat.cast_sub (by omega : 1 ≤ 2 * n)]
    push_cast; rfl
  rw [h1, h2]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h2n1 : 2 * (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h2n2 : 2 * (n : ℝ) - 2 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  push_cast
  rw [show 2 * (n : ℝ) - 2 = 2 * (n - 1) by ring]
  field_simp [hn0, hn1, h2n1]

private theorem probDecOrbits_three (n : ℕ) (hn : 3 ≤ n) :
    probDecOrbits n 3 =
      3 * ((n : ℝ) + 1) * (n - 2) / (4 * (2 * n - 1) * (2 * n - 3)) := by
  rw [probDecOrbits_ratio_prod n 3 (by omega) hn]
  have h1 : (∏ i ∈ range 3, ((n - i : ℕ) : ℝ)) = (n : ℝ) * (n - 1) * (n - 2) := by
    rw [prod_range_succ, prod_range_succ, prod_range_one, tsub_zero,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)]
    push_cast; rfl
  have h2 : (∏ i ∈ range 3, ((2 * n - i : ℕ) : ℝ)) =
      (2 * (n : ℝ)) * (2 * n - 1) * (2 * n - 2) := by
    rw [prod_range_succ, prod_range_succ, prod_range_one, tsub_zero,
      Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_sub (by omega : 2 ≤ 2 * n)]
    push_cast; rfl
  rw [h1, h2]
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h2n1 : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
  have h2n2 : 2 * (n : ℝ) - 2 ≠ 0 := by linarith
  have h2n3 : 2 * (n : ℝ) - 3 ≠ 0 := by linarith
  push_cast
  rw [show 2 * (n : ℝ) - 2 = 2 * (n - 1) by ring]
  field_simp [hn0, hn1, h2n1, h2n3]
  ring

private theorem probDecOrbits_four (n : ℕ) (hn : 4 ≤ n) :
    probDecOrbits n 4 =
      ((n : ℝ) + 1) * (n - 3) / (2 * (2 * n - 1) * (2 * n - 3)) := by
  rw [probDecOrbits_ratio_prod n 4 (by omega) hn]
  have h1 : (∏ i ∈ range 4, ((n - i : ℕ) : ℝ)) = (n : ℝ) * (n - 1) * (n - 2) * (n - 3) := by
    rw [prod_range_succ, prod_range_succ, prod_range_succ, prod_range_one, tsub_zero,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
      Nat.cast_sub (by omega : 3 ≤ n)]
    push_cast; rfl
  have h2 : (∏ i ∈ range 4, ((2 * n - i : ℕ) : ℝ)) =
      (2 * (n : ℝ)) * (2 * n - 1) * (2 * n - 2) * (2 * n - 3) := by
    rw [prod_range_succ, prod_range_succ, prod_range_succ, prod_range_one, tsub_zero,
      Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_sub (by omega : 2 ≤ 2 * n),
      Nat.cast_sub (by omega : 3 ≤ 2 * n)]
    push_cast; rfl
  rw [h1, h2]
  have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have h2n1 : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
  have h2n2 : 2 * (n : ℝ) - 2 ≠ 0 := by linarith
  have h2n3 : 2 * (n : ℝ) - 3 ≠ 0 := by linarith
  have h2n4 : 2 * (n : ℝ) - 4 ≠ 0 := by linarith
  push_cast
  rw [show 2 * (n : ℝ) - 4 = 2 * (n - 2) by ring, show 2 * (n : ℝ) - 2 = 2 * (n - 1) by ring]
  field_simp [hn0, hn1, hn2, h2n1, h2n3]
  ring

private theorem probDecOrbits_succ_lt (n k : ℕ) (hk : 2 ≤ k) (hkn : k + 1 ≤ n) :
    probDecOrbits n (k + 1) < ((k + 1 : ℝ) / (2 * k)) * probDecOrbits n k := by
  rw [probDecOrbits_ratio_prod n (k + 1) (by omega) hkn,
    probDecOrbits_ratio_prod n k (by omega) (by omega),
    prod_range_succ, prod_range_succ]
  have hkn_r : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
  have hk_r : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hnk : (0 : ℝ) < n - k := by linarith
  have h2nk : (0 : ℝ) < 2 * n - k := by linarith
  have h2nk1 : (0 : ℝ) < 2 * n - (k + 1) := by linarith
  have hnum_pos : 0 < ∏ i ∈ range k, ((n - i : ℕ) : ℝ) :=
    prod_pos fun i hi ↦ by rw [mem_range] at hi; exact_mod_cast (by omega : 0 < n - i)
  have hden_pos : 0 < ∏ i ∈ range k, ((2 * n - i : ℕ) : ℝ) :=
    prod_pos fun i hi ↦ by rw [mem_range] at hi; exact_mod_cast (by omega : 0 < 2 * n - i)
  rw [Nat.cast_sub (by omega : k ≤ n), Nat.cast_sub (by omega : k ≤ 2 * n)]
  have hratio : ((n : ℝ) - k) / (2 * n - (k + 1)) < 1 / 2 := by
    rw [div_lt_div_iff₀ h2nk1 (by norm_num)]
    linarith
  push_cast
  have hrew : ((k : ℝ) + 1) * ((n + 1 : ℝ) / (2 * n - (k + 1))) *
        ((∏ i ∈ range k, ((n - i : ℕ) : ℝ)) * ((n : ℝ) - k) /
          ((∏ i ∈ range k, ((2 * n - i : ℕ) : ℝ)) * (2 * (n : ℝ) - k))) =
      (((k : ℝ) + 1) / k) * (((n : ℝ) - k) / (2 * n - (k + 1))) *
        ((k : ℝ) * ((n + 1 : ℝ) / (2 * n - k)) *
          ((∏ i ∈ range k, ((n - i : ℕ) : ℝ)) / (∏ i ∈ range k, ((2 * n - i : ℕ) : ℝ)))) := by
    field_simp [h2nk.ne', h2nk1.ne', hden_pos.ne']
  rw [hrew]
  have hfac_pos : 0 < (k : ℝ) * ((n + 1 : ℝ) / (2 * n - k)) *
      ((∏ i ∈ range k, ((n - i : ℕ) : ℝ)) / (∏ i ∈ range k, ((2 * n - i : ℕ) : ℝ))) := by
    positivity
  have h1 : (((k : ℝ) + 1) / k) * (((n : ℝ) - k) / (2 * n - (k + 1))) <
      ((k + 1 : ℝ) / (2 * k)) := by
    rw [show ((k + 1 : ℝ) / (2 * k)) = (((k : ℝ) + 1) / k) * (1 / 2) by ring]
    exact mul_lt_mul_of_pos_left hratio (by positivity)
  exact mul_lt_mul_of_pos_right h1 hfac_pos

/-- **Lemma 3.11 (part 1).** For `n > 2` and `k ∈ {1, 2, 3}`, `p_C(n, k) > k / 2^{k+1}`. -/
theorem lemma_3_11_lt (n k : ℕ) (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hk3 : k ≤ 3) :
    (k : ℝ) / 2 ^ (k + 1) < probDecOrbits n k := by
  have hn_r : (3 : ℝ) ≤ n := by exact_mod_cast hn
  interval_cases k
  · rw [probDecOrbits_one n (by omega), lt_div_iff₀ (by linarith)]
    push_cast; linarith
  · rw [probDecOrbits_two n (by omega), lt_div_iff₀ (by linarith)]
    push_cast; linarith
  · rw [probDecOrbits_three n hn, lt_div_iff₀ (by nlinarith)]
    push_cast; nlinarith

/-- **Lemma 3.11 (part 2).** For `n > 2` and `k ≥ 4`, `p_C(n, k) < k / 2^{k+1}`. -/
theorem lemma_3_11_ge (n k : ℕ) (_hn : 3 ≤ n) (hk : 4 ≤ k) :
    probDecOrbits n k < (k : ℝ) / 2 ^ (k + 1) := by
  by_cases hkn : k ≤ n
  · induction k, hk using Nat.le_induction with
    | base =>
      rw [probDecOrbits_four n hkn,
        div_lt_iff₀ (by nlinarith [show (4 : ℝ) ≤ n by exact_mod_cast hkn])]
      have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hkn
      push_cast
      nlinarith
    | succ k hk ih =>
      have hstep := probDecOrbits_succ_lt n k (by omega) hkn
      have ih' := ih (by omega)
      have hmul : ((k + 1 : ℝ) / (2 * k)) * probDecOrbits n k <
          ((k + 1 : ℝ) / (2 * k)) * ((k : ℝ) / 2 ^ (k + 1)) :=
        mul_lt_mul_of_pos_left ih' (by positivity)
      have heq : ((k + 1 : ℝ) / (2 * k)) * ((k : ℝ) / 2 ^ (k + 1)) =
          ((k + 1 : ℕ) : ℝ) / 2 ^ (k + 1 + 1) := by
        have hk0 : (k : ℝ) ≠ 0 := by positivity
        rw [pow_succ']
        push_cast
        field_simp [hk0]
        ring
      linarith
  · have hzero : #{f ∈ decOrderPres n | numOrbits f = k} = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro f hf
      rw [mem_filter] at hf
      have hf_mono := (mem_decOrderPres.mp hf.1).1
      rw [numOrbits_eq_card_fix hf_mono] at hf
      have hle : #{i : Fin n | f i = i} ≤ n := by
        simpa [card_fin] using card_le_univ (univ.filter fun i : Fin n ↦ f i = i)
      omega
    simp only [probDecOrbits, hzero, Nat.cast_zero, zero_div]
    positivity

/-! ### Theorem 3.19: Idempotents of `𝒞_n` -/

open scoped Classical in
/-- **Theorem 3.19 (idempotent count).** For `n ≥ 1`, `𝒞_n` has `2^{n - 1}` idempotents. -/
theorem card_idempotent_decOrderPres (n : ℕ) (hn : 1 ≤ n) :
    #{f ∈ decOrderPres n | Function.comp f f = f} = 2 ^ (n - 1) := by
  rw [← card_fin (n - 1), ← card_powerset]
  refine card_nbij'
    (fun f ↦ univ.filter fun i : Fin (n - 1) ↦ f ⟨i.1 + 1, by omega⟩ = ⟨i.1 + 1, by omega⟩)
    (fun S i ↦
      if h : ({j : Fin n | j ≤ i ∧ (j.1 = 0 ∨ ∃ a ∈ S, j.1 = a.1 + 1)} : Finset (Fin n)).Nonempty
      then ({j : Fin n | j ≤ i ∧ (j.1 = 0 ∨ ∃ a ∈ S, j.1 = a.1 + 1)} : Finset (Fin n)).max' h
      else ⟨0, hn⟩)
    (fun f _ ↦ mem_powerset.mpr (subset_univ _))
    (fun S _ ↦ ?_) (fun f hf ↦ ?_) (fun S _ ↦ ?_)
  · simp only [mem_coe, mem_filter]
    let fixSet : Finset (Fin n) := {j : Fin n | j.1 = 0 ∨ ∃ a ∈ S, j.1 = a.1 + 1}
    have h0_mem : ∀ i : Fin n, (⟨0, hn⟩ : Fin n) ∈
        ({j : Fin n | j ≤ i ∧ (j.1 = 0 ∨ ∃ a ∈ S, j.1 = a.1 + 1)} : Finset (Fin n)) :=
      fun i ↦ mem_filter.mpr ⟨mem_univ _, Fin.mk_le_mk.mpr (Nat.zero_le _), Or.inl rfl⟩
    have hne : ∀ i : Fin n,
        ({j : Fin n | j ≤ i ∧ (j.1 = 0 ∨ ∃ a ∈ S, j.1 = a.1 + 1)} : Finset (Fin n)).Nonempty :=
      fun i ↦ ⟨⟨0, hn⟩, h0_mem i⟩
    have hmono : Monotone (fun i : Fin n ↦
        if h : ({j : Fin n | j ≤ i ∧ (j.1 = 0 ∨ ∃ a ∈ S, j.1 = a.1 + 1)} : Finset (Fin n)).Nonempty
        then ({j : Fin n | j ≤ i ∧ (j.1 = 0 ∨ ∃ a ∈ S, j.1 = a.1 + 1)} : Finset (Fin n)).max' h
        else ⟨0, hn⟩) := by
      intro i1 i2 hi
      simp only [hne i1, hne i2, ↓reduceDIte]
      refine max'_le _ _ _ fun j hj ↦ ?_
      rw [mem_filter] at hj
      exact le_max' _ j (mem_filter.mpr ⟨mem_univ _, hj.2.1.trans hi, hj.2.2⟩)
    have hdec : ∀ i : Fin n,
        (if h : ({j : Fin n | j ≤ i ∧ (j.1 = 0 ∨ ∃ a ∈ S, j.1 = a.1 + 1)} : Finset (Fin n)).Nonempty
         then ({j : Fin n | j ≤ i ∧ (j.1 = 0 ∨ ∃ a ∈ S, j.1 = a.1 + 1)} : Finset (Fin n)).max' h
         else ⟨0, hn⟩) ≤ i := by
      intro i
      simp only [hne i, ↓reduceDIte]
      exact (mem_filter.mp (max'_mem _ (hne i))).2.1
    refine ⟨mem_decOrderPres.mpr ⟨hmono, hdec⟩, ?_⟩
    funext i
    dsimp only [Function.comp_apply]
    simp only [hne i, ↓reduceDIte]
    have hne_m := hne
      (({j : Fin n | j ≤ i ∧ (j.1 = 0 ∨ ∃ a ∈ S, j.1 = a.1 + 1)} : Finset (Fin n)).max' (hne i))
    simp only [hne_m, ↓reduceDIte]
    exact le_antisymm (mem_filter.mp (max'_mem _ hne_m)).2.1
      (le_max' _ _ (mem_filter.mpr ⟨mem_univ _, le_rfl, (mem_filter.mp (max'_mem _ (hne i))).2.2⟩))
  · simp only [mem_coe, mem_filter] at hf
    obtain ⟨hf_dec, hf_idem⟩ := hf
    obtain ⟨hf_mono, hf_le⟩ := mem_decOrderPres.mp hf_dec
    have hf0 : f ⟨0, hn⟩ = ⟨0, hn⟩ := Fin.ext (Nat.le_zero.mp (Fin.le_def.mp (hf_le ⟨0, hn⟩)))
    funext i
    dsimp only
    have hmem_fi : f i ∈ ({j : Fin n | j ≤ i ∧
        (j.1 = 0 ∨ ∃ a ∈ univ.filter (fun a : Fin (n - 1) ↦
          f ⟨a.1 + 1, by omega⟩ = ⟨a.1 + 1, by omega⟩), j.1 = a.1 + 1)} : Finset (Fin n)) := by
      refine mem_filter.mpr ⟨mem_univ _, hf_le i, ?_⟩
      by_cases hfi0 : (f i).1 = 0
      · exact Or.inl hfi0
      · right
        refine ⟨⟨(f i).1 - 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩,
          by dsimp only; omega⟩
        have hff : f (f i) = f i := congrFun hf_idem i
        have hsub : (⟨(f i).1 - 1 + 1, by omega⟩ : Fin n) = f i := Fin.ext (by dsimp only; omega)
        rw [hsub]
        exact hff
    have hne : ({j : Fin n | j ≤ i ∧
        (j.1 = 0 ∨ ∃ a ∈ univ.filter (fun a : Fin (n - 1) ↦
          f ⟨a.1 + 1, by omega⟩ = ⟨a.1 + 1, by omega⟩), j.1 = a.1 + 1)} :
          Finset (Fin n)).Nonempty :=
      ⟨f i, hmem_fi⟩
    simp only [hne, ↓reduceDIte]
    apply le_antisymm
    · refine max'_le _ _ _ fun j hj ↦ ?_
      rw [mem_filter] at hj
      have hfj : f j = j := by
        rcases hj.2.2 with hj0 | ⟨a, ha, hja⟩
        · have hj_eq : j = ⟨0, hn⟩ := Fin.ext hj0
          rw [hj_eq, hf0]
        · rw [mem_filter] at ha
          have hj_eq : j = ⟨a.1 + 1, by omega⟩ := Fin.ext hja
          rw [hj_eq, ha.2]
      rw [← hfj]
      exact hf_mono hj.2.1
    · exact le_max' _ (f i) hmem_fi
  · ext a
    simp only [mem_filter, mem_univ, true_and]
    have hne : ({j : Fin n | j ≤ ⟨a.1 + 1, by omega⟩ ∧
        (j.1 = 0 ∨ ∃ b ∈ S, j.1 = b.1 + 1)} : Finset (Fin n)).Nonempty :=
      ⟨⟨0, hn⟩, mem_filter.mpr ⟨mem_univ _, Fin.mk_le_mk.mpr (Nat.zero_le _), Or.inl rfl⟩⟩
    simp only [hne, ↓reduceDIte]
    constructor
    · intro ha
      have hmem := mem_filter.mp (max'_mem _ hne)
      rw [ha] at hmem
      rcases hmem.2.2 with h0 | ⟨b, hb, hba⟩
      · exact absurd h0 (by simp)
      · have hba' : b = a := Fin.ext (by dsimp only at hba; omega)
        exact hba' ▸ hb
    · intro ha
      refine le_antisymm (mem_filter.mp (max'_mem _ hne)).2.1 ?_
      exact le_max' _ (⟨a.1 + 1, by omega⟩ : Fin n)
        (mem_filter.mpr ⟨mem_univ _, le_rfl, Or.inr ⟨a, ha, rfl⟩⟩)

/-- **Theorem 3.19 (asymptotic ratio).** The proportion `R_n = |E(𝒞_n)| / |𝒞_n|` of idempotents
in `𝒞_n` satisfies `R_n ~ √(π n) (n + 1) / 2^{n + 1}` as `n → ∞`. -/
theorem theorem_3_19 :
    Tendsto (fun n : ℕ ↦
        ((#{f ∈ decOrderPres n | Function.comp f f = f} : ℝ) / (#(decOrderPres n) : ℝ)) /
          (Real.sqrt (Real.pi * n) * (n + 1) / 2 ^ (n + 1)))
      atTop (𝓝 1) := by
  have heq : ∀ n : ℕ, 1 ≤ n →
      ((#{f ∈ decOrderPres n | Function.comp f f = f} : ℝ) / (#(decOrderPres n) : ℝ)) /
        (Real.sqrt (Real.pi * n) * (n + 1) / 2 ^ (n + 1)) =
      (Stirling.stirlingSeq n ^ 2 / Stirling.stirlingSeq (2 * n)) / √Real.pi := by
    intro n hn
    rw [card_idempotent_decOrderPres n hn, theorem_3_1]
    have hcat : (catalan n : ℝ) = ((2 * n).choose n : ℝ) / (n + 1) := by
      have hmul : (n + 1) * catalan n = (2 * n).choose n := by
        rw [catalan_eq_centralBinom_div, Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom n),
          Nat.centralBinom_eq_two_mul_choose]
      have hmul_r : ((n : ℝ) + 1) * (catalan n : ℝ) = ((2 * n).choose n : ℝ) := by
        exact_mod_cast hmul
      rw [eq_div_iff (by positivity), mul_comm, hmul_r]
    have hcb : (2 * n).choose n * (Nat.factorial n * Nat.factorial n) = Nat.factorial (2 * n) := by
      have h := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
      rw [show 2 * n - n = n by omega] at h
      rw [← mul_assoc]
      exact h
    have hn_pos : (0 : ℝ) < n := by positivity
    have hst1 : Stirling.stirlingSeq n =
        (Nat.factorial n : ℝ) / (√(2 * n) * ((n : ℝ) / Real.exp 1) ^ n) := by
      rw [Stirling.stirlingSeq]
    have hst2 : Stirling.stirlingSeq (2 * n) =
        (Nat.factorial (2 * n) : ℝ) /
          (√(2 * (2 * n)) * ((2 * (n : ℝ)) / Real.exp 1) ^ (2 * n)) := by
      rw [Stirling.stirlingSeq]; push_cast; rfl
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
    have hchoose_eq : ((2 * n - 1).choose (n - 1) : ℝ) = ((2 * n).choose n : ℝ) / 2 := by
      have hsucc := succ_mul_choose_eq' (2 * n - 1) (n - 1)
      rw [show 2 * n - 1 + 1 = 2 * n by omega, show n - 1 + 1 = n by omega] at hsucc
      have hsucc_r : (2 * (n : ℝ)) * ((2 * n - 1).choose (n - 1) : ℝ) =
          (n : ℝ) * ((2 * n).choose n : ℝ) := by exact_mod_cast hsucc
      rw [← mul_left_inj' hn_pos.ne']
      linarith
    have hcb_div : ((2 * n).choose n : ℝ) =
        (Nat.factorial (2 * n) : ℝ) / ((Nat.factorial n : ℝ) ^ 2) := by
      have hcb_r : ((2 * n).choose n : ℝ) * ((Nat.factorial n : ℝ) * (Nat.factorial n : ℝ)) =
          (Nat.factorial (2 * n) : ℝ) := by exact_mod_cast hcb
      rw [eq_div_iff (by positivity), ← hcb_r]; ring
    have hsqrt2 : √(2 * (2 * (n : ℝ))) = 2 * √n := by
      rw [show 2 * (2 * (n : ℝ)) = 2 ^ 2 * n by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have hpow2 : ((2 * (n : ℝ)) / Real.exp 1) ^ (2 * n) =
        (4 : ℝ) ^ n * ((n : ℝ) / Real.exp 1) ^ (2 * n) := by
      rw [show (2 * (n : ℝ)) / Real.exp 1 = 2 * ((n : ℝ) / Real.exp 1) by ring, mul_pow, pow_mul]
      norm_num
    have hpow_2n : ((n : ℝ) / Real.exp 1) ^ (2 * n) = (((n : ℝ) / Real.exp 1) ^ n) ^ 2 := by
      rw [pow_mul']
    have hsq_n : √(2 * (n : ℝ)) ^ 2 = 2 * n := Real.sq_sqrt (by positivity)
    have hsp : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hst1_pos : 0 < Stirling.stirlingSeq n :=
      lt_of_lt_of_le hsp (Stirling.sqrt_pi_le_stirlingSeq (by omega))
    have hst2_pos : 0 < Stirling.stirlingSeq (2 * n) :=
      lt_of_lt_of_le hsp (Stirling.sqrt_pi_le_stirlingSeq (by omega))
    have h2pow : (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (n + 1) = (4 : ℝ) ^ n := by
      rw [← pow_add, show n - 1 + (n + 1) = 2 * n by omega, pow_mul]
      norm_num
    push_cast
    rw [hcat, hcb_div, hfact1, hfact2, hsqrt2, hpow2, Real.sqrt_mul Real.pi_pos.le]
    simp only [mul_pow, hsq_n, ← hpow_2n]
    have hch_ne : ((Nat.factorial (2 * n) : ℝ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hpi_n : √Real.pi * √(n : ℝ) ≠ 0 := by positivity
    have h4pow : (4 : ℝ) ^ n = 2 ^ (n - 1) * 2 ^ (n + 1) := h2pow.symm
    field_simp
    rw [Real.sq_sqrt (by positivity), h4pow]
    ring
  have hlim1 : Tendsto (fun n : ℕ ↦ Stirling.stirlingSeq n) atTop (𝓝 √Real.pi) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi
  have hlim2 : Tendsto (fun n : ℕ ↦ Stirling.stirlingSeq (2 * n)) atTop (𝓝 √Real.pi) :=
    hlim1.comp (tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun n hn ↦ by omega⟩)
  have hsp : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hlim_ratio : Tendsto
      (fun n : ℕ ↦ (Stirling.stirlingSeq n ^ 2 / Stirling.stirlingSeq (2 * n)) / √Real.pi)
      atTop (𝓝 ((√Real.pi ^ 2 / √Real.pi) / √Real.pi)) :=
    ((hlim1.pow 2).div hlim2 hsp).div_const √Real.pi
  have hval : (√Real.pi ^ 2 / √Real.pi) / √Real.pi = 1 := by
    field_simp [hsp]
  rw [hval] at hlim_ratio
  exact hlim_ratio.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ (heq n hn).symm⟩)

end Papers.arxiv_2611_15369

