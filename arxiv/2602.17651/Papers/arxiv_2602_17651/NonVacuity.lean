/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suvradip Chakraborty, James Hulett,
   Dakshita Khurana, and Kabir Tomer, "Non-Trivial Zero-Knowledge Implies One-Way Functions",
   arXiv:2602.17651v1, 2026. Original paper copyright (c) 2026 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties.
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_17651.AmplificationAndPrivateCoin

/-!
# Non-Vacuity Witnesses

Unconditional instantiations of `CompModel`, `NIZKProtocol`, `PublicCoinZKProtocol`, and
`PrivateCoinZKProtocol` demonstrating that the custom structures and joint hypotheses in
`Papers.arxiv_2602_17651` are consistent and non-vacuous.
-/

namespace Papers.arxiv_2602_17651

public section

/-- Trivial computational model in which all predicates hold, witnessing consistency of
`CompModel` axioms. -/
@[expose] noncomputable def trivialCompModel : CompModel where
  IsUniformPPT := fun _ ↦ True
  IsNonUniformPPT := fun _ ↦ True
  IsUniformDet := fun _ ↦ True
  uniform_to_nonuniform := by intros; trivial
  det_to_uniform := by intros; trivial
  nonuniform_precomp := by intros; trivial
  nonuniform_bind := by intros; trivial
  nonuniform_repeat := by intros; trivial
  det_comp := by intros; trivial
  det_fst := trivial
  det_snd := trivial
  det_pair := by intros; trivial
  det_first_accept := by intros; trivial
  det_count_any := by intros; trivial
  det_count_and := by intros; trivial
  uniform_unif := by intros; trivial
  nonuniform_iter := by intros; trivial
  det_fin_get := by intros; trivial
  det_fin_update := by intros; trivial
  det_const_false_vec := by intros; trivial
  det_if := by intros; trivial
  nonuniform_if := by intros; trivial
  det_fin_lt := by intros; trivial
  det_fin_tabulate := by intros; trivial
  det_bitsToFin_lt := by intros; trivial
  det_bitsToFin := by intros; trivial
  det_const_false := by intros; trivial
  InIoPpoly := fun _ ↦ True
  ioBPPpoly_subset_ioPpoly := by intros; trivial
  InNP := fun _ ↦ False
  InBPP := fun _ ↦ True

/-- Trivial language `L(x) = true` for all `x`. -/
@[expose] def allTrueLang : Lang := fun _ _ ↦ true

/-- Unconditional `NIZKProtocol` witness on `allTrueLang` with zero errors. -/
noncomputable def trivialNIZK :
    NIZKProtocol trivialCompModel allTrueLang (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) where
  crsLen := fun _ ↦ 1
  prfLen := fun _ ↦ 1
  simRandLen := fun _ ↦ 1
  hcrsLen := ⟨1, one_pos, 0, fun _ ↦ by norm_num⟩
  hprfLen := ⟨1, one_pos, 0, fun _ ↦ by norm_num⟩
  hsimRandLen := ⟨1, one_pos, 0, fun _ ↦ by norm_num⟩
  gen := fun _ ↦ FinDist.pure (fun _ ↦ false)
  gen_uniform := trivial
  pro := fun _ _ _ ↦ FinDist.pure (fun _ ↦ false)
  ver := fun _ _ _ _ ↦ true
  sim := fun _ _ _ ↦ (fun _ ↦ false, fun _ ↦ false)
  ver_det := trivial
  sim_det := trivial
  completeness := fun n x _ ↦ by
    simp [eventProb, FinDist.bind, FinDist.pure]
  soundness := fun _ _ ↦ ⟨0, fun _ _ _ hx ↦ by simp [allTrueLang] at hx⟩
  zeroKnowledge := fun D _ ↦ ⟨0, fun n _ x _ ↦ by
    simp_rw [FinDist.pure_bind]
    have h1 : (FinDist.uniform (BitString 1)).bind
        (fun _ ↦ D n (x, (fun _ ↦ false, fun _ ↦ false))) =
        D n (x, (fun _ ↦ false, fun _ ↦ false)) := by
      cases hD : D n (x, (fun _ ↦ false, fun _ ↦ false))
      simp only [FinDist.bind, FinDist.mk.injEq]
      funext b
      rw [← Finset.sum_mul, (FinDist.uniform (BitString 1)).sum_eq_one, one_mul]
    rw [h1, sub_self, abs_zero]⟩

/-- Unconditional `PublicCoinZKProtocol` witness on `allTrueLang` with zero errors. -/
noncomputable def trivialPublicCoinZK :
    PublicCoinZKProtocol trivialCompModel allTrueLang (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) where
  r := fun _ ↦ 1
  r_pos := fun _ ↦ Nat.one_pos
  r_poly := ⟨1, one_pos, 0, fun _ ↦ by norm_num⟩
  msgLen := fun _ ↦ 1
  chalLen := fun _ ↦ 0
  simRandLen := fun _ ↦ 1
  msgLen_poly := ⟨1, one_pos, 0, fun _ ↦ by norm_num⟩
  chalLen_poly := ⟨1, one_pos, 0, fun _ ↦ by norm_num⟩
  simRandLen_poly := ⟨1, one_pos, 0, fun _ ↦ by norm_num⟩
  pro := fun _ _ _ _ ↦ FinDist.pure (fun _ ↦ false)
  ver := fun _ _ _ ↦ true
  sim := fun _ _ _ ↦ (fun _ _ ↦ false, fun _ _ ↦ false)
  ver_det := trivial
  sim_det := trivial
  trans_pack_det := trivial
  rS_proj_det := trivial
  sim_prefix_det := trivial
  completeness := fun n x _ ↦ by
    have htr : zkRunTranscript (chalLen := 0)
        (fun (_ : Fin 1) _ ↦ FinDist.pure (fun _ : Fin 1 ↦ false)) =
        FinDist.pure (fun _ _ ↦ false, fun _ _ ↦ false) := by
      rw [zkRunTranscript, zkRunFrom]
      simp only [Nat.zero_lt_one, ↓reduceDIte, FinDist.pure_bind]
      have h0 : zkRunFrom (chalLen := 0)
          (fun (_ : Fin 1) _ ↦ FinDist.pure (fun _ : Fin 1 ↦ false)) 1 =
          FinDist.pure := by
        funext t
        rw [zkRunFrom]
        simp
      simp_rw [h0]
      simp only [FinDist.bind, FinDist.pure, FinDist.uniform, FinDist.mk.injEq]
      funext tr
      have huniq : ∀ c : BitString 0, c = (fun _ ↦ false) := fun c ↦ funext fun i ↦ i.elim0
      have hcard : (Fintype.card (BitString 0) : ℝ) = 1 := by simp
      rw [Finset.sum_eq_single (fun _ ↦ false)]
      · simp
      · intro c _ hc; exact False.elim (hc (huniq c))
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [htr]
    simp [eventProb, FinDist.pure]
  soundness := fun _ _ ↦ ⟨0, fun _ _ _ hx ↦ by simp [allTrueLang] at hx⟩
  zeroKnowledge := fun D _ ↦ ⟨0, fun n _ x _ ↦ by
    have htr : zkRunTranscript (chalLen := 0)
        (fun (_ : Fin 1) _ ↦ FinDist.pure (fun _ : Fin 1 ↦ false)) =
        FinDist.pure (fun _ _ ↦ false, fun _ _ ↦ false) := by
      rw [zkRunTranscript, zkRunFrom]
      simp only [Nat.zero_lt_one, ↓reduceDIte, FinDist.pure_bind]
      have h0 : zkRunFrom (chalLen := 0)
          (fun (_ : Fin 1) _ ↦ FinDist.pure (fun _ : Fin 1 ↦ false)) 1 =
          FinDist.pure := by
        funext t
        rw [zkRunFrom]
        simp
      simp_rw [h0]
      simp only [FinDist.bind, FinDist.pure, FinDist.uniform, FinDist.mk.injEq]
      funext tr
      have huniq : ∀ c : BitString 0, c = (fun _ ↦ false) := fun c ↦ funext fun i ↦ i.elim0
      have hcard : (Fintype.card (BitString 0) : ℝ) = 1 := by simp
      rw [Finset.sum_eq_single (fun _ ↦ false)]
      · simp
      · intro c _ hc; exact False.elim (hc (huniq c))
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [htr, FinDist.pure_bind]
    have hsim : (FinDist.uniform (BitString 1)).bind
        (fun _ ↦ D n (x, (fun _ _ ↦ false, fun _ _ ↦ false))) =
        D n (x, (fun _ _ ↦ false, fun _ _ ↦ false)) := by
      cases hD : D n (x, (fun _ _ ↦ false, fun _ _ ↦ false))
      simp only [FinDist.bind, FinDist.mk.injEq]
      funext b
      rw [← Finset.sum_mul, (FinDist.uniform (BitString 1)).sum_eq_one, one_mul]
    rw [hsim, sub_self, abs_zero]⟩

/-- Unconditional `PrivateCoinZKProtocol` witness on `allTrueLang` with zero errors. -/
noncomputable def trivialPrivateCoinZK :
    PrivateCoinZKProtocol trivialCompModel allTrueLang (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) where
  r := fun _ ↦ 1
  r_pos := fun _ ↦ Nat.one_pos
  r_poly := ⟨1, one_pos, 0, fun _ ↦ by norm_num⟩
  msgLen := fun _ ↦ 1
  chalLen := fun _ ↦ 1
  verRandLen := fun _ ↦ 1
  simRandLen := fun _ ↦ 1
  msgLen_poly := ⟨1, one_pos, 0, fun _ ↦ by norm_num⟩
  chalLen_poly := ⟨1, one_pos, 0, fun _ ↦ by norm_num⟩
  verRandLen_poly := ⟨1, one_pos, 0, fun _ ↦ by norm_num⟩
  simRandLen_poly := ⟨1, one_pos, 0, fun _ ↦ by norm_num⟩
  pro := fun _ _ _ _ ↦ FinDist.pure (fun _ ↦ false)
  verMsg := fun _ _ _ _ _ ↦ fun _ ↦ false
  verMsg_uniform := trivial
  verDec := fun _ _ _ _ ↦ true
  verDec_uniform := trivial
  sim := fun _ _ _ ↦ (fun _ _ ↦ false, fun _ _ ↦ false)
  sim_uniform := trivial
  chalPack := fun _ _ _ ↦ false
  chalPack_uniform := trivial
  completeness := ⟨0, fun n _ x _ ↦ by
    simp only [Fin.foldl_succ_last, Fin.foldl_zero, FinDist.pure_bind]
    have hsum : eventProb (FinDist.pure true) id = (1 : ℝ) := by simp [eventProb, FinDist.pure]
    simp only [eventProb_bind, hsum, mul_one]
    have hunif := (FinDist.uniform (BitString 1)).sum_eq_one
    linarith⟩
  soundness := fun _ _ ↦ ⟨0, fun _ _ _ hx ↦ by simp [allTrueLang] at hx⟩
  zeroKnowledge := fun D _ ↦ ⟨0, fun n _ x _ ↦ by
    simp only [Fin.foldl_succ_last, Fin.foldl_zero, FinDist.pure_bind]
    have heq : ∀ k : Fin 1,
        (Function.update (privEmptyTrans 1 1 1).1 k (fun _ ↦ false),
         Function.update (privEmptyTrans 1 1 1).2 k (fun _ ↦ false)) =
        (fun _ _ ↦ false, fun _ _ ↦ false) := fun k ↦ by
      ext i j <;> simp [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero k, privEmptyTrans]
    simp_rw [heq]
    have h1 : (FinDist.uniform (BitString 1)).bind
        (fun _ ↦ D n (x, (fun _ _ ↦ false, fun _ _ ↦ false))) =
        D n (x, (fun _ _ ↦ false, fun _ _ ↦ false)) := by
      cases hD : D n (x, (fun _ _ ↦ false, fun _ _ ↦ false))
      simp only [FinDist.bind, FinDist.mk.injEq]
      funext b
      rw [← Finset.sum_mul, (FinDist.uniform (BitString 1)).sum_eq_one, one_mul]
    rw [h1, sub_self, abs_zero]⟩

/-- Joint non-vacuity check: `trivialNIZK`, `trivialPublicCoinZK`, `trivialPrivateCoinZK`,
`Negligible (fun _ ↦ 0)`, and `NoticeablyLt (fun _ ↦ 0) (fun _ ↦ 1)` hold unconditionally. -/
example :
    Nonempty (NIZKProtocol trivialCompModel allTrueLang (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)) ∧
    Nonempty (PublicCoinZKProtocol trivialCompModel allTrueLang
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)) ∧
    Nonempty (PrivateCoinZKProtocol trivialCompModel allTrueLang
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)) ∧
    Negligible (fun _ ↦ (0 : ℝ)) ∧
    NoticeablyLt (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) := by
  refine ⟨⟨trivialNIZK⟩, ⟨trivialPublicCoinZK⟩, ⟨trivialPrivateCoinZK⟩, ?_, ?_⟩
  · intro p _ hp0
    exact ⟨0, fun n _ ↦ by simpa using div_pos one_pos (hp0 n)⟩
  · refine ⟨fun _ ↦ 2, ⟨2, by norm_num, 0, fun _ ↦ by norm_num⟩, fun _ ↦ by norm_num,
      0, fun _ _ ↦ by norm_num⟩

end

end Papers.arxiv_2602_17651
