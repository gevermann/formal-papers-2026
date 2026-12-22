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

public import Papers.arxiv_2602_17651.ZKToOWF

/-!
# Section 4.2 (Reduction): Multi-Round ZK Hybrid Telescoping and OWF Theorem

Continuation of `Papers.arxiv_2602_17651.ZKToOWF`: defines the `r(n)`-round hybrid
transcripts `zkHybrid` / `zkHybridMid`, proves `clm_zk_hyb_1`, `clm_zk_hyb_2`, `clm_zk_hyb_main`,
`zk_inductive_telescoping`, `lem_zk_p_tilde_good`, `thm_zk_to_owf_wc`, and `cor_zk_to_owf`.
-/

namespace Papers.arxiv_2602_17651

open scoped BigOperators

public section

private lemma finDist_bind_pure {α : Type*} [Fintype α] [DecidableEq α] (μ : FinDist α) :
    μ.bind FinDist.pure = μ := by
  cases μ
  simp only [FinDist.bind, FinDist.pure, FinDist.mk.injEq]
  funext y
  simp

private lemma finDist_bind_const {α β : Type*} [Fintype α] [Fintype β]
    (μ : FinDist α) (ν : FinDist β) :
    μ.bind (fun _ ↦ ν) = ν := by
  cases ν
  simp only [FinDist.bind, FinDist.mk.injEq]
  funext y
  rw [← Finset.sum_mul, μ.sum_eq_one, one_mul]

private lemma eventProb_pure {α : Type*} [Fintype α] [DecidableEq α]
    (a : α) (E : α → Bool) :
    eventProb (FinDist.pure a) E = if E a = true then 1 else 0 := by
  simp only [eventProb, FinDist.pure]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hne; simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma pow_clog_two_lt_two_mul {m : ℕ} (hm : 1 ≤ m) :
    2 ^ Nat.clog 2 m < 2 * m := by
  by_cases hm1 : m = 1
  · subst hm1; simp
  · have hm2 : 2 ≤ m := by omega
    have hpos : 0 < Nat.clog 2 m := by
      by_contra h0
      have hle : Nat.clog 2 m ≤ 0 := by omega
      have := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mp hle
      omega
    have hpred : 2 ^ (Nat.clog 2 m - 1) < m := by
      by_contra hge
      push Not at hge
      have hle := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hge
      omega
    calc 2 ^ Nat.clog 2 m = 2 ^ (Nat.clog 2 m - 1 + 1) := by rw [Nat.sub_add_cancel hpos]
      _ = 2 * 2 ^ (Nat.clog 2 m - 1) := by rw [pow_succ']
      _ < 2 * m := Nat.mul_lt_mul_of_pos_left hpred (by norm_num)

/-- Hybrid transcript `H_k` (`0 ≤ k ≤ r(n)`): takes the `k`-round prefix `zkMaskPrefix k` from
`Sim(x; r_S)` and completes rounds `k .. r(n) - 1` using `zkProverTilde`. -/
@[expose] noncomputable def zkHybrid {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PublicCoinZKProtocol M L εc εs εzk)
    (N : ∀ n, BitString n → BitString ((zkSampler P).mOut n) →
      FinDist (BitString ((zkSampler P).mIn n)))
    (n : ℕ) (x : BitString n) (k : ℕ) :
    FinDist (ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) :=
  (FinDist.uniform (BitString (P.simRandLen n))).bind fun rS ↦
    zkRunFrom (zkProverTilde P N n x) k (zkMaskPrefix k (P.sim n x rS))

/-- Intermediate hybrid `H'_k` (`k < r(n)`): takes prefix `zkMaskPrefix k` and round-`k` message
from `Sim(x; r_S)`, samples a fresh uniform challenge `c_k`, and completes rounds `k+1 .. r(n)-1`
with `zkProverTilde`. -/
@[expose] noncomputable def zkHybridMid {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PublicCoinZKProtocol M L εc εs εzk)
    (N : ∀ n, BitString n → BitString ((zkSampler P).mOut n) →
      FinDist (BitString ((zkSampler P).mIn n)))
    (n : ℕ) (x : BitString n) (k : ℕ) (hk : k < P.r n) :
    FinDist (ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) :=
  (FinDist.uniform (BitString (P.simRandLen n))).bind fun rS ↦
    let z := zkMaskPrefix k (P.sim n x rS)
    let a := (P.sim n x rS).1 ⟨k, hk⟩
    (FinDist.uniform (BitString (P.chalLen n))).bind fun c ↦
      zkRunFrom (zkProverTilde P N n x) (k + 1)
        (Function.update z.1 ⟨k, hk⟩ a, Function.update z.2 ⟨k, hk⟩ c)

private lemma zkHybrid_zero {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PublicCoinZKProtocol M L εc εs εzk)
    (N : ∀ n, BitString n → BitString ((zkSampler P).mOut n) →
      FinDist (BitString ((zkSampler P).mIn n)))
    (n : ℕ) (x : BitString n) :
    zkHybrid P N n x 0 = zkRunTranscript (zkProverTilde P N n x) := by
  have hmask : ∀ t : ZKTrans (P.r n) (P.msgLen n) (P.chalLen n),
      zkMaskPrefix 0 t = (fun _ _ ↦ false, fun _ _ ↦ false) := by
    intro t; ext i j <;> simp [zkMaskPrefix]
  simp only [zkHybrid, hmask, zkRunTranscript]
  exact finDist_bind_const _ _

private lemma zkHybrid_rounds {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PublicCoinZKProtocol M L εc εs εzk)
    (N : ∀ n, BitString n → BitString ((zkSampler P).mOut n) →
      FinDist (BitString ((zkSampler P).mIn n)))
    (n : ℕ) (x : BitString n) :
    zkHybrid P N n x (P.r n) =
      (FinDist.uniform (BitString (P.simRandLen n))).bind fun rS ↦
        FinDist.pure (P.sim n x rS) := by
  simp only [zkHybrid]
  congr 1; funext rS
  have hmask : zkMaskPrefix (P.r n) (P.sim n x rS) = P.sim n x rS := by
    ext i j <;> simp [zkMaskPrefix]
  rw [hmask]
  unfold zkRunFrom
  simp [lt_self_iff_false]

/-- Claim 1 (`clm_zk_hyb_1`): replacing round-`k` of `zkProverTilde` by `Sim`'s round-`k`
message in `H_k` incurs statistical distance at most `2 * r(n) * δ`. -/
lemma clm_zk_hyb_1 {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PublicCoinZKProtocol M L εc εs εzk)
    (N : ∀ n, BitString n → BitString ((zkSampler P).mOut n) →
      FinDist (BitString ((zkSampler P).mIn n)))
    (n : ℕ) (x : BitString n) {δ : ℝ}
    (hδ : statDist (samplerRealPair (zkSampler P) n x)
      (samplerExtrapPair (zkSampler P) N n x) ≤ δ)
    (k : ℕ) (hk : k < P.r n) :
    statDist (zkHybrid P N n x k) (zkHybridMid P N n x k hk) ≤ 2 * (P.r n : ℝ) * δ := by
  let cont : BitString (P.simRandLen n) × ZKTrans (P.r n) (P.msgLen n) (P.chalLen n) →
      FinDist (ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) :=
    fun p ↦
      (FinDist.uniform (BitString (P.chalLen n))).bind fun c ↦
        zkRunFrom (zkProverTilde P N n x) (k + 1)
          (Function.update p.2.1 ⟨k, hk⟩ ((P.sim n x p.1).1 ⟨k, hk⟩),
           Function.update p.2.2 ⟨k, hk⟩ c)
  have hreal : (zkRoundRealPair P n x k).bind cont = zkHybridMid P N n x k hk := by
    simp only [zkRoundRealPair, zkHybridMid, FinDist.bind_assoc]
    congr 1; funext rS
    rw [FinDist.pure_bind]
  have hextrap : (zkRoundExtrapPair P N n x k).bind cont = zkHybrid P N n x k := by
    simp only [zkRoundExtrapPair, zkHybrid, FinDist.bind_assoc]
    congr 1; funext rS
    conv_rhs => unfold zkRunFrom
    simp only [hk, ↓reduceDIte, zkProverTilde, FinDist.bind_assoc]
    congr 1; funext r'
    dsimp only [cont]
    rw [FinDist.pure_bind, FinDist.pure_bind]
  rw [← hextrap, ← hreal]
  exact le_trans (statDist_bind_le _ _ cont)
    (by rw [statDist_symm]; exact statDist_round_le P N n x hδ k hk)

private lemma zkRunFrom_eq_foldl_from {r msgLen chalLen : ℕ}
    (nextMsg : Fin r → ZKTrans r msgLen chalLen → FinDist (BitString msgLen))
    (k : ℕ) (t : ZKTrans r msgLen chalLen) :
    zkRunFrom nextMsg k t =
      Fin.foldl r
        (fun acc (j : Fin r) ↦
          if k ≤ j.1 then
            acc.bind fun tr ↦ (nextMsg j tr).bind fun a ↦
              (FinDist.uniform (BitString chalLen)).bind fun c ↦
                FinDist.pure (Function.update tr.1 j a, Function.update tr.2 j c)
          else acc)
        (FinDist.pure t) := by
  have hmain : ∀ (m : ℕ) (hm : m ≤ r),
      (Fin.foldl m
        (fun acc (j : Fin m) ↦
          if k ≤ j.1 then
            acc.bind fun tr ↦ (nextMsg ⟨j.1, by omega⟩ tr).bind fun a ↦
              (FinDist.uniform (BitString chalLen)).bind fun c ↦
                FinDist.pure (Function.update tr.1 ⟨j.1, by omega⟩ a,
                  Function.update tr.2 ⟨j.1, by omega⟩ c)
          else acc)
        (FinDist.pure t)).bind (zkRunFrom nextMsg (max k m)) =
      zkRunFrom nextMsg k t := by
    intro m hm
    induction m with
    | zero =>
      rw [Fin.foldl_zero, FinDist.pure_bind]
      simp
    | succ m ih =>
      rw [Fin.foldl_succ_last]
      simp only [Fin.val_last]
      by_cases hkm : k ≤ m
      · simp only [hkm, ↓reduceIte, FinDist.bind_assoc]
        rw [show max k (m + 1) = m + 1 by omega]
        have hstep : ∀ (h : m < r) (tr : ZKTrans r msgLen chalLen),
            ((nextMsg ⟨m, h⟩ tr).bind fun a ↦
              (FinDist.uniform (BitString chalLen)).bind fun c ↦
                FinDist.pure (Function.update tr.1 ⟨m, h⟩ a,
                  Function.update tr.2 ⟨m, h⟩ c)).bind
                (zkRunFrom nextMsg (m + 1)) =
              zkRunFrom nextMsg m tr := by
          intro h tr
          conv_rhs => unfold zkRunFrom
          simp only [h, ↓reduceDIte, FinDist.bind_assoc]
          congr 1; funext a
          congr 1; funext c
          rw [FinDist.pure_bind]
        trans ((Fin.foldl m
            (fun acc (j : Fin m) ↦
              if k ≤ j.1 then
                acc.bind fun tr ↦ (nextMsg ⟨j.1, by omega⟩ tr).bind fun a ↦
                  (FinDist.uniform (BitString chalLen)).bind fun c ↦
                    FinDist.pure (Function.update tr.1 ⟨j.1, by omega⟩ a,
                      Function.update tr.2 ⟨j.1, by omega⟩ c)
              else acc)
            (FinDist.pure t)).bind (zkRunFrom nextMsg m))
        · congr 1
          funext tr
          trans ((nextMsg ⟨m, hm⟩ tr).bind fun a ↦
              (FinDist.uniform (BitString chalLen)).bind fun c ↦
                FinDist.pure (Function.update tr.1 ⟨m, hm⟩ a,
                  Function.update tr.2 ⟨m, hm⟩ c)).bind
            (zkRunFrom nextMsg (m + 1))
          · rw [FinDist.bind_assoc]
            congr 1; funext a
            rw [FinDist.bind_assoc]
          · exact hstep hm tr
        · have ih' := ih (Nat.le_of_lt hm)
          rw [show max k m = m by omega] at ih'
          exact ih'
      · have hnot : ¬ (k ≤ m) := hkm
        simp only [hnot, ↓reduceIte]
        rw [show max k (m + 1) = max k m by omega]
        exact ih (Nat.le_of_lt hm)
  have hres := hmain r le_rfl
  by_cases hkr : k ≤ r
  · rw [show max k r = r by omega] at hres
    have hend : zkRunFrom nextMsg r = FinDist.pure := by
      funext tr; unfold zkRunFrom; simp [lt_self_iff_false]
    rw [hend, finDist_bind_pure] at hres
    exact hres.symm
  · have hfold_pure : ∀ (m : ℕ) (hm : m ≤ r),
        Fin.foldl m
          (fun acc (j : Fin m) ↦
            if k ≤ j.1 then
              acc.bind fun tr ↦ (nextMsg ⟨j.1, by omega⟩ tr).bind fun a ↦
                (FinDist.uniform (BitString chalLen)).bind fun c ↦
                  FinDist.pure (Function.update tr.1 ⟨j.1, by omega⟩ a,
                    Function.update tr.2 ⟨j.1, by omega⟩ c)
            else acc)
          (FinDist.pure t) = FinDist.pure t := by
      intro m hm
      induction m with
      | zero => rw [Fin.foldl_zero]
      | succ m ih =>
        rw [Fin.foldl_succ_last]
        simp only [Fin.val_last, show ¬ (k ≤ m) by omega, ↓reduceIte]
        exact ih (Nat.le_of_lt hm)
    rw [hfold_pure r le_rfl]
    unfold zkRunFrom
    simp [show ¬ (k < r) by omega]

private lemma zkRunFrom_maskPrefix_le {r msgLen chalLen : ℕ}
    (nextMsg : Fin r → ZKTrans r msgLen chalLen → FinDist (BitString msgLen))
    (m k : ℕ) (hmk : m ≤ k) (t : ZKTrans r msgLen chalLen) :
    (zkRunFrom nextMsg k t).bind (fun tr ↦ FinDist.pure (zkMaskPrefix m tr)) =
      FinDist.pure (zkMaskPrefix m t) := by
  have hgen : ∀ d k (t : ZKTrans r msgLen chalLen), r - k ≤ d → m ≤ k →
      (zkRunFrom nextMsg k t).bind (fun tr ↦ FinDist.pure (zkMaskPrefix m tr)) =
        FinDist.pure (zkMaskPrefix m t) := by
    intro d
    induction d with
    | zero =>
      intro k t hle _
      have hk : ¬ (k < r) := by omega
      unfold zkRunFrom
      simp [hk, FinDist.pure_bind]
    | succ d ih =>
      intro k t hle hmk'
      by_cases hk : k < r
      · unfold zkRunFrom
        simp only [hk, ↓reduceDIte, FinDist.bind_assoc]
        have hstep : ∀ a c,
            (zkRunFrom nextMsg (k + 1)
              (Function.update t.1 ⟨k, hk⟩ a, Function.update t.2 ⟨k, hk⟩ c)).bind
                (fun tr ↦ FinDist.pure (zkMaskPrefix m tr)) =
              FinDist.pure (zkMaskPrefix m t) := by
          intro a c
          have hsub := ih (k + 1)
            (Function.update t.1 ⟨k, hk⟩ a, Function.update t.2 ⟨k, hk⟩ c)
            (by omega) (by omega)
          rw [hsub]
          congr 1
          ext i j
          · by_cases hi : i.1 < m
            · have hne : i ≠ ⟨k, hk⟩ := fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega
              simp [zkMaskPrefix, hi, Function.update_of_ne hne]
            · simp [zkMaskPrefix, hi]
          · by_cases hi : i.1 < m
            · have hne : i ≠ ⟨k, hk⟩ := fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega
              simp [zkMaskPrefix, hi, Function.update_of_ne hne]
            · simp [zkMaskPrefix, hi]
        simp_rw [hstep, finDist_bind_const]
      · unfold zkRunFrom
        simp [hk, FinDist.pure_bind]
  exact hgen r k t (by omega) hmk

private lemma zkRunFrom_bind_foldl {r msgLen chalLen : ℕ}
    (nextMsg : Fin r → ZKTrans r msgLen chalLen → FinDist (BitString msgLen))
    (m : ℕ) (hm : m ≤ r) (t : ZKTrans r msgLen chalLen) :
    (Fin.foldl m
      (fun acc (j : Fin m) ↦
        acc.bind fun tr ↦ (nextMsg ⟨j.1, by omega⟩ tr).bind fun a ↦
          (FinDist.uniform (BitString chalLen)).bind fun c ↦
            FinDist.pure (Function.update tr.1 ⟨j.1, by omega⟩ a,
              Function.update tr.2 ⟨j.1, by omega⟩ c))
      (FinDist.pure t)).bind (zkRunFrom nextMsg m) =
      zkRunFrom nextMsg 0 t := by
  induction m with
  | zero => rw [Fin.foldl_zero, FinDist.pure_bind]
  | succ m ih =>
    rw [Fin.foldl_succ_last, FinDist.bind_assoc]
    have hstep : ∀ tr : ZKTrans r msgLen chalLen,
        ((nextMsg ⟨m, hm⟩ tr).bind fun a ↦
          (FinDist.uniform (BitString chalLen)).bind fun c ↦
            FinDist.pure (Function.update tr.1 ⟨m, hm⟩ a,
              Function.update tr.2 ⟨m, hm⟩ c)).bind (zkRunFrom nextMsg (m + 1)) =
          zkRunFrom nextMsg m tr := by
      intro tr
      conv_rhs => unfold zkRunFrom
      have hm' : m < r := hm
      simp only [hm', ↓reduceDIte, FinDist.bind_assoc]
      congr 1; funext a
      congr 1; funext c
      rw [FinDist.pure_bind]
    simp only [Fin.val_last]
    simp_rw [hstep]
    exact ih (Nat.le_of_lt hm)

private lemma zkRunFrom_split_round {r msgLen chalLen : ℕ}
    (nextMsg : Fin r → ZKTrans r msgLen chalLen → FinDist (BitString msgLen))
    (k : ℕ) (hk : k < r) (t : ZKTrans r msgLen chalLen) :
    (zkRunFrom nextMsg 0 t).bind (fun tr ↦ FinDist.pure (zkMaskPrefix (k + 1) tr)) =
      ((zkRunFrom nextMsg 0 t).bind fun tr ↦
        (FinDist.uniform (BitString chalLen)).bind fun c ↦
          FinDist.pure (Function.update (zkMaskPrefix k tr).1 ⟨k, hk⟩ (tr.1 ⟨k, hk⟩),
            Function.update (zkMaskPrefix k tr).2 ⟨k, hk⟩ c)) := by
  have hsplit : ∀ (m : ℕ) (hm : m ≤ r), ∀ t₀,
      zkRunFrom nextMsg 0 t₀ =
        (Fin.foldl m
          (fun acc (j : Fin m) ↦
            acc.bind fun tr ↦ (nextMsg ⟨j.1, lt_of_lt_of_le j.2 hm⟩ tr).bind fun a ↦
              (FinDist.uniform (BitString chalLen)).bind fun c ↦
                FinDist.pure (Function.update tr.1 ⟨j.1, lt_of_lt_of_le j.2 hm⟩ a,
                  Function.update tr.2 ⟨j.1, lt_of_lt_of_le j.2 hm⟩ c))
          (FinDist.pure t₀)).bind (zkRunFrom nextMsg m) := by
    intro m hm t₀
    exact (zkRunFrom_bind_foldl nextMsg m hm t₀).symm
  rw [hsplit k (Nat.le_of_lt hk) t, FinDist.bind_assoc, FinDist.bind_assoc]
  congr 1; funext t₁
  have hunfold : zkRunFrom nextMsg k t₁ = (nextMsg ⟨k, hk⟩ t₁).bind fun a ↦
      (FinDist.uniform (BitString chalLen)).bind fun c ↦
        zkRunFrom nextMsg (k + 1)
          (Function.update t₁.1 ⟨k, hk⟩ a, Function.update t₁.2 ⟨k, hk⟩ c) := by
    conv_lhs => unfold zkRunFrom
    simp [hk]
  rw [hunfold, FinDist.bind_assoc, FinDist.bind_assoc]
  congr 1; funext a
  simp only [FinDist.bind_assoc]
  have hlhs : ∀ c,
      ((zkRunFrom nextMsg (k + 1)
          (Function.update t₁.1 ⟨k, hk⟩ a, Function.update t₁.2 ⟨k, hk⟩ c)).bind
          fun tr ↦ FinDist.pure (zkMaskPrefix (k + 1) tr)) =
        FinDist.pure (Function.update (zkMaskPrefix k t₁).1 ⟨k, hk⟩ a,
          Function.update (zkMaskPrefix k t₁).2 ⟨k, hk⟩ c) := by
    intro c
    rw [zkRunFrom_maskPrefix_le nextMsg (k + 1) (k + 1) le_rfl]
    congr 1
    ext i j
    · by_cases hi : i.1 < k + 1
      · by_cases hik : i = ⟨k, hk⟩
        · subst hik; simp [zkMaskPrefix]
        · have hik' : i.1 < k := by
            have hne := Fin.val_ne_of_ne hik; dsimp at hne; omega
          simp only [zkMaskPrefix, hi, ↓reduceIte, hik', Function.update_of_ne hik]
      · have hne : i ≠ ⟨k, hk⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        have hk_not : ¬ (i.1 < k) := by omega
        simp only [zkMaskPrefix, hi, ↓reduceIte, hk_not, Function.update_of_ne hne]
    · by_cases hi : i.1 < k + 1
      · by_cases hik : i = ⟨k, hk⟩
        · subst hik; simp [zkMaskPrefix]
        · have hik' : i.1 < k := by
            have hne := Fin.val_ne_of_ne hik; dsimp at hne; omega
          simp only [zkMaskPrefix, hi, ↓reduceIte, hik', Function.update_of_ne hik]
      · have hne : i ≠ ⟨k, hk⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        have hk_not : ¬ (i.1 < k) := by omega
        simp only [zkMaskPrefix, hi, ↓reduceIte, hk_not, Function.update_of_ne hne]
  have hrhs : ∀ c : BitString chalLen,
      ((zkRunFrom nextMsg (k + 1)
          (Function.update t₁.1 ⟨k, hk⟩ a, Function.update t₁.2 ⟨k, hk⟩ c)).bind
          fun tr ↦ (FinDist.uniform (BitString chalLen)).bind fun c' ↦
            FinDist.pure (Function.update (zkMaskPrefix k tr).1 ⟨k, hk⟩ (tr.1 ⟨k, hk⟩),
              Function.update (zkMaskPrefix k tr).2 ⟨k, hk⟩ c')) =
        (FinDist.uniform (BitString chalLen)).bind fun c' ↦
          FinDist.pure (Function.update (zkMaskPrefix k t₁).1 ⟨k, hk⟩ a,
            Function.update (zkMaskPrefix k t₁).2 ⟨k, hk⟩ c') := by
    intro c
    have hmask : (zkRunFrom nextMsg (k + 1)
        (Function.update t₁.1 ⟨k, hk⟩ a, Function.update t₁.2 ⟨k, hk⟩ c)).bind
          (fun tr ↦ FinDist.pure (zkMaskPrefix (k + 1) tr)) =
        FinDist.pure (Function.update (zkMaskPrefix k t₁).1 ⟨k, hk⟩ a,
          Function.update (zkMaskPrefix k t₁).2 ⟨k, hk⟩ c) := hlhs c
    have hproj : ∀ tr : ZKTrans r msgLen chalLen,
        (Function.update (zkMaskPrefix k tr).1 ⟨k, hk⟩ (tr.1 ⟨k, hk⟩),
         Function.update (zkMaskPrefix k tr).2 ⟨k, hk⟩ c) =
          (Function.update (zkMaskPrefix k (zkMaskPrefix (k + 1) tr)).1 ⟨k, hk⟩
              ((zkMaskPrefix (k + 1) tr).1 ⟨k, hk⟩),
           Function.update (zkMaskPrefix k (zkMaskPrefix (k + 1) tr)).2 ⟨k, hk⟩ c) := by
      intro tr; ext i j <;> by_cases hik : i = ⟨k, hk⟩
      · subst hik; simp [zkMaskPrefix]
      · simp only [zkMaskPrefix, Function.update_of_ne hik]
        split_ifs <;> first | rfl | omega
      · subst hik; simp [zkMaskPrefix]
      · simp only [zkMaskPrefix, Function.update_of_ne hik]
        split_ifs <;> first | rfl | omega
    have hcomp :
        ((zkRunFrom nextMsg (k + 1)
            (Function.update t₁.1 ⟨k, hk⟩ a, Function.update t₁.2 ⟨k, hk⟩ c)).bind
            fun tr ↦ FinDist.pure (zkMaskPrefix (k + 1) tr)).bind
          (fun z ↦ (FinDist.uniform (BitString chalLen)).bind fun c' ↦
            FinDist.pure (Function.update (zkMaskPrefix k z).1 ⟨k, hk⟩ (z.1 ⟨k, hk⟩),
              Function.update (zkMaskPrefix k z).2 ⟨k, hk⟩ c')) =
        (zkRunFrom nextMsg (k + 1)
            (Function.update t₁.1 ⟨k, hk⟩ a, Function.update t₁.2 ⟨k, hk⟩ c)).bind
          fun tr ↦ (FinDist.uniform (BitString chalLen)).bind fun c' ↦
            FinDist.pure (Function.update (zkMaskPrefix k tr).1 ⟨k, hk⟩ (tr.1 ⟨k, hk⟩),
              Function.update (zkMaskPrefix k tr).2 ⟨k, hk⟩ c') := by
      rw [FinDist.bind_assoc]
      congr 1; funext tr
      rw [FinDist.pure_bind]
      congr 1; funext c'
      congr 1
      ext i j <;> by_cases hik : i = ⟨k, hk⟩
      · subst hik; simp [zkMaskPrefix]
      · simp only [zkMaskPrefix, Function.update_of_ne hik]
        split_ifs <;> first | rfl | omega
      · subst hik; simp [zkMaskPrefix]
      · simp only [zkMaskPrefix, Function.update_of_ne hik]
        split_ifs <;> first | rfl | omega
    rw [← hcomp, hmask, FinDist.pure_bind]
    congr 1; funext c'
    congr 1
    ext i j <;> by_cases hik : i = ⟨k, hk⟩
    · subst hik; simp
    · by_cases hi : i.1 < k <;> simp [zkMaskPrefix, hi, Function.update_of_ne hik]
    · subst hik; simp
    · by_cases hi : i.1 < k <;> simp [zkMaskPrefix, hi, Function.update_of_ne hik]
  simp_rw [hlhs, hrhs]
  symm
  simp only [FinDist.bind, FinDist.mk.injEq]
  funext d
  rw [← Finset.sum_mul, show (∑ i : BitString chalLen,
    (FinDist.uniform (BitString chalLen)).prob i) = 1 by simp [FinDist.uniform], one_mul]

/-- PPT distinguisher for `zkHybridMid` (replaces round-`k` challenge with uniform `c`). -/
@[expose] noncomputable def zkHybDistMid {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PublicCoinZKProtocol M L εc εs εzk)
    (N : ∀ n, BitString n → BitString ((zkSampler P).mOut n) →
      FinDist (BitString ((zkSampler P).mIn n)))
    (n : ℕ) (q : BitString n × ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) : FinDist Bool :=
  (FinDist.uniform (BitString (zkRoundBits P n))).bind fun jBits ↦
    let k := bitsToNat jBits
    if h : k < P.r n then
      let z := zkMaskPrefix k q.2
      let a := q.2.1 ⟨k, h⟩
      (FinDist.uniform (BitString (P.chalLen n))).bind fun c ↦
        (zkRunFrom (zkProverTilde P N n q.1) (k + 1)
          (Function.update z.1 ⟨k, h⟩ a, Function.update z.2 ⟨k, h⟩ c)).bind fun tr' ↦
          FinDist.pure (P.ver n q.1 tr')
    else FinDist.pure false

/-- PPT distinguisher for `zkHybrid (k + 1)` (uses the transcript's own round-`k` challenge). -/
@[expose] noncomputable def zkHybDistNext {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PublicCoinZKProtocol M L εc εs εzk)
    (N : ∀ n, BitString n → BitString ((zkSampler P).mOut n) →
      FinDist (BitString ((zkSampler P).mIn n)))
    (n : ℕ) (q : BitString n × ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) : FinDist Bool :=
  (FinDist.uniform (BitString (zkRoundBits P n))).bind fun jBits ↦
    let k := bitsToNat jBits
    if _h : k < P.r n then
      (zkRunFrom (zkProverTilde P N n q.1) (k + 1) (zkMaskPrefix (k + 1) q.2)).bind fun tr' ↦
        FinDist.pure (P.ver n q.1 tr')
    else FinDist.pure false

private lemma zkRoundBits_poly {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PublicCoinZKProtocol M L εc εs εzk) :
    PolyBounded (fun n ↦ (zkRoundBits P n : ℝ)) := by
  obtain ⟨C, hC, d, hb⟩ := P.r_poly
  refine ⟨C, hC, d, fun n ↦ le_trans ?_ (hb n)⟩
  have hle : zkRoundBits P n ≤ P.r n := by
    dsimp only [zkRoundBits]
    have hclog : ∀ m : ℕ, 1 ≤ m → Nat.clog 2 m ≤ m := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0; simp
        · have hle_m : Nat.clog 2 (m + 1) ≤ Nat.clog 2 m + 1 := by
            rw [Nat.clog_le_iff_le_pow (by norm_num)]
            calc m + 1 ≤ 2 * m := by omega
              _ ≤ 2 * 2 ^ Nat.clog 2 m := Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by norm_num) m)
              _ = 2 ^ (Nat.clog 2 m + 1) := by rw [pow_succ']
          have := ih (by omega)
          omega
    exact hclog (P.r n) (P.r_pos n)
  exact Nat.cast_le.mpr hle

private lemma zkRunTail_isNonUniformPPT {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PublicCoinZKProtocol M L εc εs εzk)
    (N : ∀ n, BitString n → BitString ((zkSampler P).mOut n) →
      FinDist (BitString ((zkSampler P).mIn n)))
    (hN : M.IsNonUniformPPT (fun n (q : BitString n × BitString ((zkSampler P).mOut n)) ↦
      N n q.1 q.2)) :
    M.IsNonUniformPPT (fun n (q : BitString n × Fin (P.r n) ×
        ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) ↦
      (zkRunFrom (zkProverTilde P N n q.1) (q.2.1.1 + 1) q.2.2).bind fun tr' ↦
        FinDist.pure (P.ver n q.1 tr')) := by
  have hPtilde := zkProverTilde_isNonUniformPPT P N hN
  let step : ∀ n, BitString n × Fin (P.r n) → Fin (P.r n) →
      ZKTrans (P.r n) (P.msgLen n) (P.chalLen n) →
      FinDist (ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) :=
    fun n p j tr ↦
      if p.2.1 < j.1 then
        (zkProverTilde P N n p.1 j tr).bind fun a ↦
          (FinDist.uniform (BitString (P.chalLen n))).bind fun c ↦
            FinDist.pure (Function.update tr.1 j a, Function.update tr.2 j c)
      else FinDist.pure tr
  have hcond : M.IsUniformDet (fun n (q : (BitString n × Fin (P.r n)) × Fin (P.r n) ×
      ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) ↦ decide (q.1.2.1 < q.2.1.1)) :=
    M.det_comp (M.det_pair (M.det_comp M.det_fst M.det_snd) (M.det_comp M.det_snd M.det_fst))
      (M.det_fin_lt P.r_poly)
  have hactive : M.IsNonUniformPPT (fun n (q : (BitString n × Fin (P.r n)) × Fin (P.r n) ×
      ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) ↦
      (zkProverTilde P N n q.1.1 q.2.1 q.2.2).bind fun a ↦
        (FinDist.uniform (BitString (P.chalLen n))).bind fun c ↦
          FinDist.pure (Function.update q.2.2.1 q.2.1 a, Function.update q.2.2.2 q.2.1 c)) := by
    have hpre : M.IsUniformDet (fun n (q : (BitString n × Fin (P.r n)) × Fin (P.r n) ×
        ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) ↦ (q.1.1, q.2.1, q.2.2)) :=
      M.det_pair (M.det_comp M.det_fst M.det_fst) M.det_snd
    have hpt := M.nonuniform_precomp hpre hPtilde
    have hchal : M.IsUniformPPT (fun n (_ : ((BitString n × Fin (P.r n)) × Fin (P.r n) ×
        ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) × BitString (P.msgLen n)) ↦
        FinDist.uniform (BitString (P.chalLen n))) :=
      M.uniform_unif P.chalLen P.chalLen_poly
    have hupd : M.IsUniformDet (fun n (p : (((BitString n × Fin (P.r n)) × Fin (P.r n) ×
        ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) × BitString (P.msgLen n)) ×
        BitString (P.chalLen n)) ↦
        (Function.update p.1.1.2.2.1 p.1.1.2.1 p.1.2,
         Function.update p.1.1.2.2.2 p.1.1.2.1 p.2)) := by
      have htr : M.IsUniformDet (fun n (q : (BitString n × Fin (P.r n)) × Fin (P.r n) ×
          ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) ↦ q.2.2) :=
        M.det_comp M.det_snd M.det_snd
      have hj : M.IsUniformDet (fun n (q : (BitString n × Fin (P.r n)) × Fin (P.r n) ×
          ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) ↦ q.2.1) :=
        M.det_comp M.det_snd M.det_fst
      have hfst1 : M.IsUniformDet (fun n (p : (((BitString n × Fin (P.r n)) × Fin (P.r n) ×
          ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) × BitString (P.msgLen n)) ×
          BitString (P.chalLen n)) ↦ p.1.1) :=
        M.det_comp M.det_fst M.det_fst
      have htr_p := M.det_comp hfst1 htr
      have hj_p := M.det_comp hfst1 hj
      exact M.det_pair
        (M.det_comp (M.det_pair (M.det_comp htr_p M.det_fst)
          (M.det_pair hj_p (M.det_comp M.det_fst M.det_snd)))
          (M.det_fin_update (β := fun n ↦ BitString (P.msgLen n)) P.r_poly))
        (M.det_comp (M.det_pair (M.det_comp htr_p M.det_snd)
          (M.det_pair hj_p M.det_snd))
          (M.det_fin_update (β := fun n ↦ BitString (P.chalLen n)) P.r_poly))
    exact M.nonuniform_bind hpt (M.nonuniform_bind (M.uniform_to_nonuniform hchal)
      (M.uniform_to_nonuniform (M.det_to_uniform hupd)))
  have hpass : M.IsNonUniformPPT (fun n (q : (BitString n × Fin (P.r n)) × Fin (P.r n) ×
      ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) ↦ FinDist.pure q.2.2) :=
    M.uniform_to_nonuniform (M.det_to_uniform (M.det_comp M.det_snd M.det_snd))
  have hstep : M.IsNonUniformPPT (fun n (q : (BitString n × Fin (P.r n)) × Fin (P.r n) ×
      ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) ↦ step n q.1 q.2.1 q.2.2) := by
    have hif := M.nonuniform_if
      (fun n (q : (BitString n × Fin (P.r n)) × Fin (P.r n) ×
        ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) ↦ decide (q.1.2.1 < q.2.1.1))
      hcond hactive hpass
    have heq : (fun n (q : (BitString n × Fin (P.r n)) × Fin (P.r n) ×
        ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) ↦
        if decide (q.1.2.1 < q.2.1.1) = true then
          (zkProverTilde P N n q.1.1 q.2.1 q.2.2).bind fun a ↦
            (FinDist.uniform (BitString (P.chalLen n))).bind fun c ↦
              FinDist.pure (Function.update q.2.2.1 q.2.1 a, Function.update q.2.2.2 q.2.1 c)
        else FinDist.pure q.2.2) =
        (fun n (q : (BitString n × Fin (P.r n)) × Fin (P.r n) ×
          ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) ↦ step n q.1 q.2.1 q.2.2) := by
      funext n q
      simp [step]
    rw [heq] at hif
    exact hif
  have hinit : M.IsUniformDet (fun n (q : (BitString n × Fin (P.r n)) ×
      ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) ↦ q.2) := M.det_snd
  have hrun : M.IsNonUniformPPT (fun n (q : (BitString n × Fin (P.r n)) ×
      ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) ↦
      zkRunFrom (zkProverTilde P N n q.1.1) (q.1.2.1 + 1) q.2) := by
    refine M.nonuniform_iter P.r P.r_poly (fun n q j tr ↦ step n q.1 j tr)
      (fun n q ↦ q.2) _ ?_ hinit ?_
    · exact M.nonuniform_precomp
        (M.det_pair (M.det_comp M.det_fst M.det_fst) M.det_snd) hstep
    · intro n q
      rw [zkRunFrom_eq_foldl_from]
      congr 1; funext acc j
      have hiff : (q.1.2.1 + 1 ≤ j.1) ↔ (q.1.2.1 < j.1) := by omega
      simp only [step, hiff]
      by_cases hlt : q.1.2.1 < j.1
      · simp [hlt]
      · simp [hlt, finDist_bind_pure]
  have hpre : M.IsNonUniformPPT (fun n (q : BitString n × Fin (P.r n) ×
      ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) ↦
      zkRunFrom (zkProverTilde P N n q.1) (q.2.1.1 + 1) q.2.2) :=
    M.nonuniform_precomp (M.det_pair (M.det_pair M.det_fst (M.det_comp M.det_snd M.det_fst))
      (M.det_comp M.det_snd M.det_snd)) hrun
  have hver : M.IsNonUniformPPT (fun n (p : (BitString n × Fin (P.r n) ×
      ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) ×
      ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) ↦ FinDist.pure (P.ver n p.1.1 p.2)) :=
    M.uniform_to_nonuniform (M.det_to_uniform (M.det_comp
      (M.det_pair (M.det_comp M.det_fst M.det_fst) M.det_snd) P.ver_det))
  exact M.nonuniform_bind hpre hver

private lemma det_zkMaskPrefix {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PublicCoinZKProtocol M L εc εs εzk) :
    M.IsUniformDet (fun n (q : Fin (P.r n) × ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) ↦
      zkMaskPrefix q.1.1 q.2) := by
  have h1 : M.IsUniformDet (fun n (q : Fin (P.r n) ×
      ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) ↦
      fun i : Fin (P.r n) ↦ if i.1 < q.1.1 then q.2.1 i else fun _ ↦ false) := by
    refine M.det_fin_tabulate P.r_poly ?_
    have hcond : M.IsUniformDet (fun n (p : (Fin (P.r n) ×
        ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) × Fin (P.r n)) ↦
        decide (p.2.1 < p.1.1.1)) :=
      M.det_comp (M.det_pair M.det_snd (M.det_comp M.det_fst M.det_fst)) (M.det_fin_lt P.r_poly)
    have ht : M.IsUniformDet (fun n (p : (Fin (P.r n) ×
        ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) × Fin (P.r n)) ↦ p.1.2.1 p.2) :=
      M.det_comp (M.det_pair (M.det_comp (M.det_comp M.det_fst M.det_snd) M.det_fst) M.det_snd)
        (M.det_fin_get P.r_poly)
    have hf : M.IsUniformDet (fun n (p : (Fin (P.r n) ×
        ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) × Fin (P.r n)) ↦
        (fun _ : Fin (P.msgLen n) ↦ false)) :=
      M.det_comp (M.det_pair (M.det_const_false_vec P.r P.msgLen P.r_poly P.msgLen_poly)
        M.det_snd) (M.det_fin_get P.r_poly)
    simpa using M.det_if _ hcond ht hf
  have h2 : M.IsUniformDet (fun n (q : Fin (P.r n) ×
      ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) ↦
      fun i : Fin (P.r n) ↦ if i.1 < q.1.1 then q.2.2 i else fun _ ↦ false) := by
    refine M.det_fin_tabulate P.r_poly ?_
    have hcond : M.IsUniformDet (fun n (p : (Fin (P.r n) ×
        ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) × Fin (P.r n)) ↦
        decide (p.2.1 < p.1.1.1)) :=
      M.det_comp (M.det_pair M.det_snd (M.det_comp M.det_fst M.det_fst)) (M.det_fin_lt P.r_poly)
    have ht : M.IsUniformDet (fun n (p : (Fin (P.r n) ×
        ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) × Fin (P.r n)) ↦ p.1.2.2 p.2) :=
      M.det_comp (M.det_pair (M.det_comp (M.det_comp M.det_fst M.det_snd) M.det_snd) M.det_snd)
        (M.det_fin_get P.r_poly)
    have hf : M.IsUniformDet (fun n (p : (Fin (P.r n) ×
        ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) × Fin (P.r n)) ↦
        (fun _ : Fin (P.chalLen n) ↦ false)) :=
      M.det_comp (M.det_pair (M.det_const_false_vec P.r P.chalLen P.r_poly P.chalLen_poly)
        M.det_snd) (M.det_fin_get P.r_poly)
    simpa using M.det_if _ hcond ht hf
  exact M.det_pair h1 h2

private lemma det_zkMaskPrefixSucc {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PublicCoinZKProtocol M L εc εs εzk) :
    M.IsUniformDet (fun n (q : Fin (P.r n) × ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) ↦
      zkMaskPrefix (q.1.1 + 1) q.2) := by
  have h1 : M.IsUniformDet (fun n (q : Fin (P.r n) ×
      ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) ↦
      fun i : Fin (P.r n) ↦ if ¬ (q.1.1 < i.1) then q.2.1 i else fun _ ↦ false) := by
    refine M.det_fin_tabulate P.r_poly ?_
    have hcond : M.IsUniformDet (fun n (p : (Fin (P.r n) ×
        ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) × Fin (P.r n)) ↦
        decide (p.1.1.1 < p.2.1)) :=
      M.det_comp (M.det_pair (M.det_comp M.det_fst M.det_fst) M.det_snd) (M.det_fin_lt P.r_poly)
    have ht : M.IsUniformDet (fun n (p : (Fin (P.r n) ×
        ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) × Fin (P.r n)) ↦ p.1.2.1 p.2) :=
      M.det_comp (M.det_pair (M.det_comp (M.det_comp M.det_fst M.det_snd) M.det_fst) M.det_snd)
        (M.det_fin_get P.r_poly)
    have hf : M.IsUniformDet (fun n (p : (Fin (P.r n) ×
        ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) × Fin (P.r n)) ↦
        (fun _ : Fin (P.msgLen n) ↦ false)) :=
      M.det_comp (M.det_pair (M.det_const_false_vec P.r P.msgLen P.r_poly P.msgLen_poly)
        M.det_snd) (M.det_fin_get P.r_poly)
    have hif := M.det_if _ hcond hf ht
    convert hif using 2
    funext p
    by_cases hlt : p.1.1.1 < p.2.1
    · simp [hlt]
    · simp [hlt]
  have h2 : M.IsUniformDet (fun n (q : Fin (P.r n) ×
      ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) ↦
      fun i : Fin (P.r n) ↦ if ¬ (q.1.1 < i.1) then q.2.2 i else fun _ ↦ false) := by
    refine M.det_fin_tabulate P.r_poly ?_
    have hcond : M.IsUniformDet (fun n (p : (Fin (P.r n) ×
        ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) × Fin (P.r n)) ↦
        decide (p.1.1.1 < p.2.1)) :=
      M.det_comp (M.det_pair (M.det_comp M.det_fst M.det_fst) M.det_snd) (M.det_fin_lt P.r_poly)
    have ht : M.IsUniformDet (fun n (p : (Fin (P.r n) ×
        ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) × Fin (P.r n)) ↦ p.1.2.2 p.2) :=
      M.det_comp (M.det_pair (M.det_comp (M.det_comp M.det_fst M.det_snd) M.det_snd) M.det_snd)
        (M.det_fin_get P.r_poly)
    have hf : M.IsUniformDet (fun n (p : (Fin (P.r n) ×
        ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) × Fin (P.r n)) ↦
        (fun _ : Fin (P.chalLen n) ↦ false)) :=
      M.det_comp (M.det_pair (M.det_const_false_vec P.r P.chalLen P.r_poly P.chalLen_poly)
        M.det_snd) (M.det_fin_get P.r_poly)
    have hif := M.det_if _ hcond hf ht
    convert hif using 2
    funext p
    by_cases hlt : p.1.1.1 < p.2.1
    · simp [hlt]
    · simp [hlt]
  have heq : (fun n (q : Fin (P.r n) × ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) ↦
      zkMaskPrefix (q.1.1 + 1) q.2) =
      (fun n (q : Fin (P.r n) × ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) ↦
        (fun i : Fin (P.r n) ↦ if ¬ (q.1.1 < i.1) then q.2.1 i else fun _ ↦ false,
         fun i : Fin (P.r n) ↦ if ¬ (q.1.1 < i.1) then q.2.2 i else fun _ ↦ false)) := by
    funext n q
    have hle_iff : ∀ i : Fin (P.r n), (i ≤ q.1) ↔ (i.1 < q.1.1 + 1) := fun i ↦ by
      rw [Fin.le_iff_val_le_val]; omega
    ext i j <;> by_cases h : i.1 < q.1.1 + 1
    · simp [zkMaskPrefix, (hle_iff i).mpr h]
    · simp [zkMaskPrefix, show ¬ (i ≤ q.1) by rw [hle_iff]; exact h]
    · simp [zkMaskPrefix, (hle_iff i).mpr h]
    · simp [zkMaskPrefix, show ¬ (i ≤ q.1) by rw [hle_iff]; exact h]
  rw [heq]
  exact M.det_pair h1 h2

lemma zkHybDistMid_isNonUniformPPT {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PublicCoinZKProtocol M L εc εs εzk)
    (N : ∀ n, BitString n → BitString ((zkSampler P).mOut n) →
      FinDist (BitString ((zkSampler P).mIn n)))
    (hN : M.IsNonUniformPPT (fun n (q : BitString n × BitString ((zkSampler P).mOut n)) ↦
      N n q.1 q.2)) :
    M.IsNonUniformPPT (zkHybDistMid P N) := by
  have htail := zkRunTail_isNonUniformPPT P N hN
  have hunif_j : M.IsUniformPPT (fun n (_ : BitString n ×
      ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) ↦
      FinDist.uniform (BitString (zkRoundBits P n))) :=
    M.uniform_unif (zkRoundBits P) (zkRoundBits_poly P)
  have hcond : M.IsUniformDet (fun n (p : (BitString n ×
      ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) × BitString (zkRoundBits P n)) ↦
      decide (bitsToNat p.2 < P.r n)) :=
    M.det_comp M.det_snd (M.det_bitsToFin_lt P.r P.r_poly)
  have hfin : M.IsUniformDet (fun n (p : (BitString n ×
      ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) × BitString (zkRoundBits P n)) ↦
      if h : bitsToNat p.2 < P.r n then (⟨bitsToNat p.2, h⟩ : Fin (P.r n))
      else ⟨0, P.r_pos n⟩) :=
    M.det_comp M.det_snd (M.det_bitsToFin P.r P.r_pos P.r_poly)
  have hchal : M.IsUniformPPT (fun n (_ : (BitString n ×
      ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) × BitString (zkRoundBits P n)) ↦
      FinDist.uniform (BitString (P.chalLen n))) :=
    M.uniform_unif P.chalLen P.chalLen_poly
  have hupd : M.IsUniformDet (fun n (p : ((BitString n ×
      ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) × BitString (zkRoundBits P n)) ×
      BitString (P.chalLen n)) ↦
      (p.1.1.1,
        (if h : bitsToNat p.1.2 < P.r n then (⟨bitsToNat p.1.2, h⟩ : Fin (P.r n))
          else ⟨0, P.r_pos n⟩,
        (Function.update (zkMaskPrefix (if h : bitsToNat p.1.2 < P.r n then
              (⟨bitsToNat p.1.2, h⟩ : Fin (P.r n)) else ⟨0, P.r_pos n⟩).1 p.1.1.2).1
            (if h : bitsToNat p.1.2 < P.r n then (⟨bitsToNat p.1.2, h⟩ : Fin (P.r n))
              else ⟨0, P.r_pos n⟩)
            (p.1.1.2.1 (if h : bitsToNat p.1.2 < P.r n then (⟨bitsToNat p.1.2, h⟩ : Fin (P.r n))
              else ⟨0, P.r_pos n⟩)),
          Function.update (zkMaskPrefix (if h : bitsToNat p.1.2 < P.r n then
              (⟨bitsToNat p.1.2, h⟩ : Fin (P.r n)) else ⟨0, P.r_pos n⟩).1 p.1.1.2).2
            (if h : bitsToNat p.1.2 < P.r n then (⟨bitsToNat p.1.2, h⟩ : Fin (P.r n))
              else ⟨0, P.r_pos n⟩) p.2)))) := by
    have hk : M.IsUniformDet (fun n (p : ((BitString n ×
        ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) × BitString (zkRoundBits P n)) ×
        BitString (P.chalLen n)) ↦
        if h : bitsToNat p.1.2 < P.r n then (⟨bitsToNat p.1.2, h⟩ : Fin (P.r n))
        else ⟨0, P.r_pos n⟩) :=
      M.det_comp M.det_fst hfin
    have htr : M.IsUniformDet (fun n (p : ((BitString n ×
        ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) × BitString (zkRoundBits P n)) ×
        BitString (P.chalLen n)) ↦ p.1.1.2) :=
      M.det_comp (M.det_comp M.det_fst M.det_fst) M.det_snd
    have ha : M.IsUniformDet (fun n (p : ((BitString n ×
        ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) × BitString (zkRoundBits P n)) ×
        BitString (P.chalLen n)) ↦ p.1.1.2.1
          (if h : bitsToNat p.1.2 < P.r n then (⟨bitsToNat p.1.2, h⟩ : Fin (P.r n))
          else ⟨0, P.r_pos n⟩)) :=
      M.det_comp (M.det_pair (M.det_comp htr M.det_fst) hk)
        (M.det_fin_get (β := fun n ↦ BitString (P.msgLen n)) P.r_poly)
    have hz : M.IsUniformDet (fun n (p : ((BitString n ×
        ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) × BitString (zkRoundBits P n)) ×
        BitString (P.chalLen n)) ↦
        zkMaskPrefix (if h : bitsToNat p.1.2 < P.r n then (⟨bitsToNat p.1.2, h⟩ : Fin (P.r n))
          else ⟨0, P.r_pos n⟩).1 p.1.1.2) :=
      M.det_comp (M.det_pair hk htr) (det_zkMaskPrefix P)
    exact M.det_pair (M.det_comp (M.det_comp M.det_fst M.det_fst) M.det_fst)
      (M.det_pair hk (M.det_pair
        (M.det_comp (M.det_pair (M.det_comp hz M.det_fst) (M.det_pair hk ha))
          (M.det_fin_update (β := fun n ↦ BitString (P.msgLen n)) P.r_poly))
        (M.det_comp (M.det_pair (M.det_comp hz M.det_snd) (M.det_pair hk M.det_snd))
          (M.det_fin_update (β := fun n ↦ BitString (P.chalLen n)) P.r_poly))))
  have hbranch_t : M.IsNonUniformPPT (fun n (p : (BitString n ×
      ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) × BitString (zkRoundBits P n)) ↦
      (FinDist.uniform (BitString (P.chalLen n))).bind fun c ↦
        (zkRunFrom (zkProverTilde P N n p.1.1)
          ((if h : bitsToNat p.2 < P.r n then (⟨bitsToNat p.2, h⟩ : Fin (P.r n))
            else ⟨0, P.r_pos n⟩).1 + 1)
          (Function.update (zkMaskPrefix (if h : bitsToNat p.2 < P.r n then
              (⟨bitsToNat p.2, h⟩ : Fin (P.r n)) else ⟨0, P.r_pos n⟩).1 p.1.2).1
            (if h : bitsToNat p.2 < P.r n then (⟨bitsToNat p.2, h⟩ : Fin (P.r n))
              else ⟨0, P.r_pos n⟩)
            (p.1.2.1 (if h : bitsToNat p.2 < P.r n then (⟨bitsToNat p.2, h⟩ : Fin (P.r n))
              else ⟨0, P.r_pos n⟩)),
           Function.update (zkMaskPrefix (if h : bitsToNat p.2 < P.r n then
              (⟨bitsToNat p.2, h⟩ : Fin (P.r n)) else ⟨0, P.r_pos n⟩).1 p.1.2).2
            (if h : bitsToNat p.2 < P.r n then (⟨bitsToNat p.2, h⟩ : Fin (P.r n))
              else ⟨0, P.r_pos n⟩) c)).bind fun tr' ↦ FinDist.pure (P.ver n p.1.1 tr')) := by
    have hht := M.nonuniform_precomp hupd htail
    exact M.nonuniform_bind (M.uniform_to_nonuniform hchal) hht
  have hbranch_f : M.IsNonUniformPPT (fun n (_ : (BitString n ×
      ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) × BitString (zkRoundBits P n)) ↦
      FinDist.pure false) :=
    M.uniform_to_nonuniform (M.det_to_uniform M.det_const_false)
  have hbranch := M.nonuniform_if _ hcond hbranch_t hbranch_f
  have hmatch : (fun n (p : (BitString n × ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) ×
      BitString (zkRoundBits P n)) ↦
      if decide (bitsToNat p.2 < P.r n) = true then
        (FinDist.uniform (BitString (P.chalLen n))).bind fun c ↦
          (zkRunFrom (zkProverTilde P N n p.1.1)
            ((if h : bitsToNat p.2 < P.r n then (⟨bitsToNat p.2, h⟩ : Fin (P.r n))
              else ⟨0, P.r_pos n⟩).1 + 1)
            (Function.update (zkMaskPrefix (if h : bitsToNat p.2 < P.r n then
                (⟨bitsToNat p.2, h⟩ : Fin (P.r n)) else ⟨0, P.r_pos n⟩).1 p.1.2).1
              (if h : bitsToNat p.2 < P.r n then (⟨bitsToNat p.2, h⟩ : Fin (P.r n))
                else ⟨0, P.r_pos n⟩)
              (p.1.2.1 (if h : bitsToNat p.2 < P.r n then (⟨bitsToNat p.2, h⟩ : Fin (P.r n))
                else ⟨0, P.r_pos n⟩)),
             Function.update (zkMaskPrefix (if h : bitsToNat p.2 < P.r n then
                (⟨bitsToNat p.2, h⟩ : Fin (P.r n)) else ⟨0, P.r_pos n⟩).1 p.1.2).2
              (if h : bitsToNat p.2 < P.r n then (⟨bitsToNat p.2, h⟩ : Fin (P.r n))
                else ⟨0, P.r_pos n⟩) c)).bind fun tr' ↦ FinDist.pure (P.ver n p.1.1 tr')
      else FinDist.pure false) =
      (fun n (p : (BitString n × ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) ×
        BitString (zkRoundBits P n)) ↦
        if h : bitsToNat p.2 < P.r n then
          (FinDist.uniform (BitString (P.chalLen n))).bind fun c ↦
            (zkRunFrom (zkProverTilde P N n p.1.1) (bitsToNat p.2 + 1)
              (Function.update (zkMaskPrefix (bitsToNat p.2) p.1.2).1 ⟨bitsToNat p.2, h⟩
                (p.1.2.1 ⟨bitsToNat p.2, h⟩),
               Function.update (zkMaskPrefix (bitsToNat p.2) p.1.2).2 ⟨bitsToNat p.2, h⟩
                c)).bind fun tr' ↦ FinDist.pure (P.ver n p.1.1 tr')
        else FinDist.pure false) := by
    funext n p
    by_cases h : bitsToNat p.2 < P.r n <;> simp [h]
  rw [hmatch] at hbranch
  unfold zkHybDistMid
  exact M.nonuniform_bind (M.uniform_to_nonuniform hunif_j) hbranch

lemma zkHybDistNext_isNonUniformPPT {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PublicCoinZKProtocol M L εc εs εzk)
    (N : ∀ n, BitString n → BitString ((zkSampler P).mOut n) →
      FinDist (BitString ((zkSampler P).mIn n)))
    (hN : M.IsNonUniformPPT (fun n (q : BitString n × BitString ((zkSampler P).mOut n)) ↦
      N n q.1 q.2)) :
    M.IsNonUniformPPT (zkHybDistNext P N) := by
  have htail := zkRunTail_isNonUniformPPT P N hN
  have hunif_j : M.IsUniformPPT (fun n (_ : BitString n ×
      ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) ↦
      FinDist.uniform (BitString (zkRoundBits P n))) :=
    M.uniform_unif (zkRoundBits P) (zkRoundBits_poly P)
  have hcond : M.IsUniformDet (fun n (p : (BitString n ×
      ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) × BitString (zkRoundBits P n)) ↦
      decide (bitsToNat p.2 < P.r n)) :=
    M.det_comp M.det_snd (M.det_bitsToFin_lt P.r P.r_poly)
  have hfin : M.IsUniformDet (fun n (p : (BitString n ×
      ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) × BitString (zkRoundBits P n)) ↦
      if h : bitsToNat p.2 < P.r n then (⟨bitsToNat p.2, h⟩ : Fin (P.r n))
      else ⟨0, P.r_pos n⟩) :=
    M.det_comp M.det_snd (M.det_bitsToFin P.r P.r_pos P.r_poly)
  have htr : M.IsUniformDet (fun n (p : (BitString n ×
      ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) × BitString (zkRoundBits P n)) ↦
      p.1.2) :=
    M.det_comp M.det_fst M.det_snd
  have hz : M.IsUniformDet (fun n (p : (BitString n ×
      ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) × BitString (zkRoundBits P n)) ↦
      zkMaskPrefix ((if h : bitsToNat p.2 < P.r n then (⟨bitsToNat p.2, h⟩ : Fin (P.r n))
        else ⟨0, P.r_pos n⟩).1 + 1) p.1.2) :=
    M.det_comp (M.det_pair hfin htr) (det_zkMaskPrefixSucc P)
  have hbranch_t := M.nonuniform_precomp
    (M.det_pair (M.det_comp M.det_fst M.det_fst) (M.det_pair hfin hz)) htail
  have hbranch_f : M.IsNonUniformPPT (fun n (_ : (BitString n ×
      ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) × BitString (zkRoundBits P n)) ↦
      FinDist.pure false) :=
    M.uniform_to_nonuniform (M.det_to_uniform M.det_const_false)
  have hbranch := M.nonuniform_if _ hcond hbranch_t hbranch_f
  have hmatch : (fun n (p : (BitString n × ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) ×
      BitString (zkRoundBits P n)) ↦
      if decide (bitsToNat p.2 < P.r n) = true then
        (zkRunFrom (zkProverTilde P N n p.1.1)
          ((if h : bitsToNat p.2 < P.r n then (⟨bitsToNat p.2, h⟩ : Fin (P.r n))
            else ⟨0, P.r_pos n⟩).1 + 1)
          (zkMaskPrefix ((if h : bitsToNat p.2 < P.r n then (⟨bitsToNat p.2, h⟩ : Fin (P.r n))
            else ⟨0, P.r_pos n⟩).1 + 1) p.1.2)).bind fun tr' ↦ FinDist.pure (P.ver n p.1.1 tr')
      else FinDist.pure false) =
      (fun n (p : (BitString n × ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) ×
        BitString (zkRoundBits P n)) ↦
        if bitsToNat p.2 < P.r n then
          (zkRunFrom (zkProverTilde P N n p.1.1) (bitsToNat p.2 + 1)
            (zkMaskPrefix (bitsToNat p.2 + 1) p.1.2)).bind fun tr' ↦
              FinDist.pure (P.ver n p.1.1 tr')
        else FinDist.pure false) := by
    funext n p
    by_cases h : bitsToNat p.2 < P.r n <;> simp [h]
  rw [hmatch] at hbranch
  unfold zkHybDistNext
  exact M.nonuniform_bind (M.uniform_to_nonuniform hunif_j) hbranch

/-- Claim 2 (`clm_zk_hyb_2`): summing across `k < r(n)`, replacing the simulator's `k`-th
challenge with a fresh uniform challenge changes the verifier's acceptance probability by at
most `4 * r(n) * ε_zk(n)` for sufficiently large `n`. -/
lemma clm_zk_hyb_2 {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PublicCoinZKProtocol M L εc εs εzk)
    (N : ∀ n, BitString n → BitString ((zkSampler P).mOut n) →
      FinDist (BitString ((zkSampler P).mIn n)))
    (hN : M.IsNonUniformPPT (fun n (q : BitString n × BitString ((zkSampler P).mOut n)) ↦
      N n q.1 q.2)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ x : BitString n, L n x = true →
      |∑ k : Fin (P.r n),
        (eventProb (zkHybridMid P N n x k.1 k.2) (P.ver n x) -
         eventProb (zkHybrid P N n x (k.1 + 1)) (P.ver n x))| ≤
        4 * (P.r n : ℝ) * εzk n := by
  obtain ⟨n₁, hn₁⟩ := P.zeroKnowledge (zkHybDistMid P N) (zkHybDistMid_isNonUniformPPT P N hN)
  obtain ⟨n₂, hn₂⟩ := P.zeroKnowledge (zkHybDistNext P N) (zkHybDistNext_isNonUniformPPT P N hN)
  refine ⟨max n₁ n₂, fun n hn x hx ↦ ?_⟩
  have hzk1 := hn₁ n (le_trans (le_max_left _ _) hn) x hx
  have hzk2 := hn₂ n (le_trans (le_max_right _ _) hn) x hx
  -- On `⟨P, V⟩(x)`, `zkHybDistMid` and `zkHybDistNext` have identical acceptance probabilities:
  have hpro_eq :
      eventProb ((zkRunTranscript (P.pro n x)).bind fun tr ↦ zkHybDistMid P N n (x, tr)) id =
      eventProb ((zkRunTranscript (P.pro n x)).bind fun tr ↦ zkHybDistNext P N n (x, tr)) id := by
    simp only [zkHybDistMid, zkHybDistNext]
    have hswap : ∀ f : BitString (zkRoundBits P n) →
        ZKTrans (P.r n) (P.msgLen n) (P.chalLen n) → FinDist Bool,
        eventProb ((zkRunTranscript (P.pro n x)).bind fun tr ↦
          (FinDist.uniform (BitString (zkRoundBits P n))).bind fun jBits ↦ f jBits tr) id =
          ∑ jBits : BitString (zkRoundBits P n),
            (FinDist.uniform (BitString (zkRoundBits P n))).prob jBits *
              eventProb ((zkRunTranscript (P.pro n x)).bind (f jBits)) id := by
      intro f
      simp_rw [eventProb_bind, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun jBits _ ↦ ?_
      refine Finset.sum_congr rfl fun tr _ ↦ by ring
    rw [hswap, hswap]
    refine Finset.sum_congr rfl fun jBits _ ↦ congrArg _ ?_
    by_cases hk : bitsToNat jBits < P.r n
    · simp only [hk, ↓reduceDIte]
      have hsplit := zkRunFrom_split_round (P.pro n x) (bitsToNat jBits) hk
        (fun _ _ ↦ false, fun _ _ ↦ false)
      let g : ZKTrans (P.r n) (P.msgLen n) (P.chalLen n) → FinDist Bool := fun z ↦
        (zkRunFrom (zkProverTilde P N n x) (bitsToNat jBits + 1) z).bind fun tr' ↦
          FinDist.pure (P.ver n x tr')
      have hl := congrArg (fun d ↦ eventProb (d.bind g) id) hsplit
      simp only [zkRunTranscript] at hl ⊢
      rw [FinDist.bind_assoc] at hl
      simp_rw [FinDist.pure_bind] at hl
      rw [FinDist.bind_assoc] at hl
      have hr_eq :
          ((zkRunFrom (P.pro n x) 0 (fun _ _ ↦ false, fun _ _ ↦ false)).bind fun tr ↦
            ((FinDist.uniform (BitString (P.chalLen n))).bind fun c ↦
              FinDist.pure (Function.update (zkMaskPrefix (bitsToNat jBits) tr).1
                  ⟨bitsToNat jBits, hk⟩ (tr.1 ⟨bitsToNat jBits, hk⟩),
                Function.update (zkMaskPrefix (bitsToNat jBits) tr).2
                  ⟨bitsToNat jBits, hk⟩ c)).bind g) =
          ((zkRunFrom (P.pro n x) 0 (fun _ _ ↦ false, fun _ _ ↦ false)).bind fun tr ↦
            (FinDist.uniform (BitString (P.chalLen n))).bind fun c ↦
              g (Function.update (zkMaskPrefix (bitsToNat jBits) tr).1
                  ⟨bitsToNat jBits, hk⟩ (tr.1 ⟨bitsToNat jBits, hk⟩),
                Function.update (zkMaskPrefix (bitsToNat jBits) tr).2
                  ⟨bitsToNat jBits, hk⟩ c)) := by
        congr 1; funext tr; rw [FinDist.bind_assoc]; simp_rw [FinDist.pure_bind]
      rw [hr_eq] at hl
      exact hl.symm
    · simp [hk]
  -- On `Sim(x)`, `zkHybDistMid` and `zkHybDistNext` compute the average over `k < P.r n`:
  have hsim_mid :
      eventProb (((FinDist.uniform (BitString (P.simRandLen n))).bind fun rS ↦
          FinDist.pure (P.sim n x rS)).bind fun tr ↦ zkHybDistMid P N n (x, tr)) id =
        (1 / (2 ^ zkRoundBits P n : ℝ)) * ∑ k : Fin (P.r n),
          eventProb (zkHybridMid P N n x k.1 k.2) (P.ver n x) := by
    rw [FinDist.bind_assoc]
    simp_rw [FinDist.pure_bind, zkHybDistMid, eventProb_bind, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsplit : ∀ jBits : BitString (zkRoundBits P n),
        (∑ rS : BitString (P.simRandLen n),
          (FinDist.uniform (BitString (P.simRandLen n))).prob rS *
            eventProb (if h : bitsToNat jBits < P.r n then
              (FinDist.uniform (BitString (P.chalLen n))).bind fun c ↦
                (zkRunFrom (zkProverTilde P N n x) (bitsToNat jBits + 1)
                  (Function.update (zkMaskPrefix (bitsToNat jBits) (P.sim n x rS)).1
                      ⟨bitsToNat jBits, h⟩ ((P.sim n x rS).1 ⟨bitsToNat jBits, h⟩),
                   Function.update (zkMaskPrefix (bitsToNat jBits) (P.sim n x rS)).2
                      ⟨bitsToNat jBits, h⟩ c)).bind fun tr' ↦
                  FinDist.pure (P.ver n x tr')
              else FinDist.pure false) id) *
          (FinDist.uniform (BitString (zkRoundBits P n))).prob jBits =
        if h : bitsToNat jBits < P.r n then
          (1 / (2 ^ zkRoundBits P n : ℝ)) *
            eventProb (zkHybridMid P N n x (bitsToNat jBits) h) (P.ver n x)
        else 0 := by
      intro jBits
      by_cases h : bitsToNat jBits < P.r n
      · simp only [h, ↓reduceDIte, zkHybridMid]
        have hterm : ∀ rS,
            eventProb ((FinDist.uniform (BitString (P.chalLen n))).bind fun c ↦
              (zkRunFrom (zkProverTilde P N n x) (bitsToNat jBits + 1)
                (Function.update (zkMaskPrefix (bitsToNat jBits) (P.sim n x rS)).1
                    ⟨bitsToNat jBits, h⟩ ((P.sim n x rS).1 ⟨bitsToNat jBits, h⟩),
                 Function.update (zkMaskPrefix (bitsToNat jBits) (P.sim n x rS)).2
                    ⟨bitsToNat jBits, h⟩ c)).bind fun tr' ↦
                FinDist.pure (P.ver n x tr')) id =
            eventProb ((FinDist.uniform (BitString (P.chalLen n))).bind fun c ↦
              zkRunFrom (zkProverTilde P N n x) (bitsToNat jBits + 1)
                (Function.update (zkMaskPrefix (bitsToNat jBits) (P.sim n x rS)).1
                    ⟨bitsToNat jBits, h⟩ ((P.sim n x rS).1 ⟨bitsToNat jBits, h⟩),
                 Function.update (zkMaskPrefix (bitsToNat jBits) (P.sim n x rS)).2
                    ⟨bitsToNat jBits, h⟩ c)) (P.ver n x) := by
          intro rS
          rw [eventProb_bind, eventProb_bind]
          congr 1; funext c
          rw [eventProb_bind]
          simp_rw [eventProb_pure, id_eq]
          simp [eventProb]
        simp_rw [hterm]
        rw [eventProb_bind, Finset.mul_sum]
        have hunif : (FinDist.uniform (BitString (zkRoundBits P n))).prob jBits =
            1 / (2 ^ zkRoundBits P n : ℝ) := by
          simp [FinDist.uniform]
        rw [hunif, mul_comm _ (1 / (2 ^ zkRoundBits P n : ℝ)), Finset.mul_sum]
      · simp [h, eventProb_pure]
    simp_rw [mul_left_comm ((FinDist.uniform (BitString (P.simRandLen n))).prob _),
      ← Finset.mul_sum, mul_comm ((FinDist.uniform (BitString (zkRoundBits P n))).prob _)]
    simp_rw [hsplit]
    have hsum_fin :
        (∑ jBits : BitString (zkRoundBits P n),
          if h : bitsToNat jBits < P.r n then
            (1 / (2 ^ zkRoundBits P n : ℝ)) *
              eventProb (zkHybridMid P N n x (bitsToNat jBits) h) (P.ver n x)
          else 0) =
        (1 / (2 ^ zkRoundBits P n : ℝ)) * ∑ k : Fin (P.r n),
          eventProb (zkHybridMid P N n x k.1 k.2) (P.ver n x) := by
      have hfilt :
          (∑ jBits : BitString (zkRoundBits P n),
            if h : bitsToNat jBits < P.r n then
              (1 / (2 ^ zkRoundBits P n : ℝ)) *
                eventProb (zkHybridMid P N n x (bitsToNat jBits) h) (P.ver n x)
            else 0) =
          ∑ jBits ∈ Finset.univ.filter (fun jBits : BitString (zkRoundBits P n) ↦
              bitsToNat jBits < P.r n),
            if h : bitsToNat jBits < P.r n then
              (1 / (2 ^ zkRoundBits P n : ℝ)) *
                eventProb (zkHybridMid P N n x (bitsToNat jBits) h) (P.ver n x)
            else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun jBits _ ↦ ?_
        by_cases h : bitsToNat jBits < P.r n <;> simp [h]
      rw [hfilt, Finset.mul_sum]
      symm
      refine Finset.sum_nbij' (fun k ↦ natToBits (zkRoundBits P n) k.1)
        (fun jBits ↦ if h : bitsToNat jBits < P.r n then ⟨bitsToNat jBits, h⟩ else ⟨0, P.r_pos n⟩)
        (fun k _ ↦ by
          have hk_pow : k.1 < 2 ^ zkRoundBits P n :=
            lt_of_lt_of_le k.2 (Nat.le_pow_clog (by norm_num) (P.r n))
          simp [bitsToNat_natToBits hk_pow])
        (fun _ _ ↦ Finset.mem_univ _)
        (fun k _ ↦ by
          have hk_pow : k.1 < 2 ^ zkRoundBits P n :=
            lt_of_lt_of_le k.2 (Nat.le_pow_clog (by norm_num) (P.r n))
          ext; simp [bitsToNat_natToBits hk_pow])
        (fun jBits hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp only [hj, ↓reduceDIte]
          exact @natToBits_bitsToNat (zkRoundBits P n) jBits)
        (fun k _ ↦ by
          have hk_pow : k.1 < 2 ^ zkRoundBits P n :=
            lt_of_lt_of_le k.2 (Nat.le_pow_clog (by norm_num) (P.r n))
          have hlt : bitsToNat (natToBits (zkRoundBits P n) k.1) < P.r n := by
            rw [bitsToNat_natToBits hk_pow]; exact k.2
          simp only [hlt, ↓reduceDIte]
          simp only [bitsToNat_natToBits hk_pow])
    exact hsum_fin
  have hsim_next :
      eventProb (((FinDist.uniform (BitString (P.simRandLen n))).bind fun rS ↦
          FinDist.pure (P.sim n x rS)).bind fun tr ↦ zkHybDistNext P N n (x, tr)) id =
        (1 / (2 ^ zkRoundBits P n : ℝ)) * ∑ k : Fin (P.r n),
          eventProb (zkHybrid P N n x (k.1 + 1)) (P.ver n x) := by
    rw [FinDist.bind_assoc]
    simp_rw [FinDist.pure_bind, zkHybDistNext, eventProb_bind, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsplit : ∀ jBits : BitString (zkRoundBits P n),
        (∑ rS : BitString (P.simRandLen n),
          (FinDist.uniform (BitString (P.simRandLen n))).prob rS *
            eventProb (if _h : bitsToNat jBits < P.r n then
              (zkRunFrom (zkProverTilde P N n x) (bitsToNat jBits + 1)
                (zkMaskPrefix (bitsToNat jBits + 1) (P.sim n x rS))).bind fun tr' ↦
                FinDist.pure (P.ver n x tr')
              else FinDist.pure false) id) *
          (FinDist.uniform (BitString (zkRoundBits P n))).prob jBits =
        if _h : bitsToNat jBits < P.r n then
          (1 / (2 ^ zkRoundBits P n : ℝ)) *
            eventProb (zkHybrid P N n x (bitsToNat jBits + 1)) (P.ver n x)
        else 0 := by
      intro jBits
      by_cases h : bitsToNat jBits < P.r n
      · simp only [h, ↓reduceDIte, zkHybrid]
        have hterm : ∀ rS,
            eventProb ((zkRunFrom (zkProverTilde P N n x) (bitsToNat jBits + 1)
              (zkMaskPrefix (bitsToNat jBits + 1) (P.sim n x rS))).bind fun tr' ↦
              FinDist.pure (P.ver n x tr')) id =
            eventProb (zkRunFrom (zkProverTilde P N n x) (bitsToNat jBits + 1)
              (zkMaskPrefix (bitsToNat jBits + 1) (P.sim n x rS))) (P.ver n x) := by
          intro rS
          rw [eventProb_bind]
          simp_rw [eventProb_pure, id_eq]
          simp [eventProb]
        simp_rw [hterm]
        rw [eventProb_bind, Finset.mul_sum]
        have hunif : (FinDist.uniform (BitString (zkRoundBits P n))).prob jBits =
            1 / (2 ^ zkRoundBits P n : ℝ) := by
          simp [FinDist.uniform]
        rw [hunif, mul_comm _ (1 / (2 ^ zkRoundBits P n : ℝ)), Finset.mul_sum]
      · simp [h, eventProb_pure]
    simp_rw [mul_left_comm ((FinDist.uniform (BitString (P.simRandLen n))).prob _),
      ← Finset.mul_sum, mul_comm ((FinDist.uniform (BitString (zkRoundBits P n))).prob _)]
    simp_rw [hsplit]
    have hfilt :
        (∑ jBits : BitString (zkRoundBits P n),
          if _h : bitsToNat jBits < P.r n then
            (1 / (2 ^ zkRoundBits P n : ℝ)) *
              eventProb (zkHybrid P N n x (bitsToNat jBits + 1)) (P.ver n x)
          else 0) =
        ∑ jBits ∈ Finset.univ.filter (fun jBits : BitString (zkRoundBits P n) ↦
            bitsToNat jBits < P.r n),
          (1 / (2 ^ zkRoundBits P n : ℝ)) *
            eventProb (zkHybrid P N n x (bitsToNat jBits + 1)) (P.ver n x) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun jBits _ ↦ ?_
      by_cases h : bitsToNat jBits < P.r n <;> simp [h]
    have hbij :
        (∑ jBits ∈ Finset.univ.filter (fun jBits : BitString (zkRoundBits P n) ↦
            bitsToNat jBits < P.r n),
          (1 / (2 ^ zkRoundBits P n : ℝ)) *
            eventProb (zkHybrid P N n x (bitsToNat jBits + 1)) (P.ver n x)) =
        ∑ k : Fin (P.r n), (1 / (2 ^ zkRoundBits P n : ℝ)) *
          eventProb (zkHybrid P N n x (k.1 + 1)) (P.ver n x) := by
      symm
      refine Finset.sum_nbij' (fun k ↦ natToBits (zkRoundBits P n) k.1)
        (fun jBits ↦ if h : bitsToNat jBits < P.r n then ⟨bitsToNat jBits, h⟩ else ⟨0, P.r_pos n⟩)
        (fun k _ ↦ by
          have hk_pow : k.1 < 2 ^ zkRoundBits P n :=
            lt_of_lt_of_le k.2 (Nat.le_pow_clog (by norm_num) (P.r n))
          simp [bitsToNat_natToBits hk_pow])
        (fun _ _ ↦ Finset.mem_univ _)
        (fun k _ ↦ by
          have hk_pow : k.1 < 2 ^ zkRoundBits P n :=
            lt_of_lt_of_le k.2 (Nat.le_pow_clog (by norm_num) (P.r n))
          ext; simp [bitsToNat_natToBits hk_pow])
        (fun jBits hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp only [hj, ↓reduceDIte]
          exact @natToBits_bitsToNat (zkRoundBits P n) jBits)
        (fun k _ ↦ by
          have hk_pow : k.1 < 2 ^ zkRoundBits P n :=
            lt_of_lt_of_le k.2 (Nat.le_pow_clog (by norm_num) (P.r n))
          simp only [bitsToNat_natToBits hk_pow])
    rw [hfilt, hbij, ← Finset.mul_sum]
  have hdiff_sim :
      |eventProb (((FinDist.uniform (BitString (P.simRandLen n))).bind fun rS ↦
          FinDist.pure (P.sim n x rS)).bind fun tr ↦ zkHybDistMid P N n (x, tr)) id -
       eventProb (((FinDist.uniform (BitString (P.simRandLen n))).bind fun rS ↦
          FinDist.pure (P.sim n x rS)).bind fun tr ↦ zkHybDistNext P N n (x, tr)) id| ≤
        2 * εzk n := by
    rw [FinDist.bind_assoc] at hsim_mid hsim_next
    simp_rw [FinDist.pure_bind] at hsim_mid hsim_next
    have hzk1' :
        |eventProb (((FinDist.uniform (BitString (P.simRandLen n))).bind fun rS ↦
            FinDist.pure (P.sim n x rS)).bind fun tr ↦ zkHybDistMid P N n (x, tr)) id -
         eventProb ((zkRunTranscript (P.pro n x)).bind fun t ↦ zkHybDistMid P N n (x, t)) id| ≤
          εzk n := by
      rw [FinDist.bind_assoc]; simp_rw [FinDist.pure_bind]; exact hzk1
    have hzk2' :
        |eventProb (((FinDist.uniform (BitString (P.simRandLen n))).bind fun rS ↦
            FinDist.pure (P.sim n x rS)).bind fun tr ↦ zkHybDistNext P N n (x, tr)) id -
         eventProb ((zkRunTranscript (P.pro n x)).bind fun t ↦ zkHybDistMid P N n (x, t)) id| ≤
          εzk n := by
      rw [FinDist.bind_assoc, hpro_eq]; simp_rw [FinDist.pure_bind]; exact hzk2
    have htri := abs_sub_le
      (eventProb (((FinDist.uniform (BitString (P.simRandLen n))).bind fun rS ↦
        FinDist.pure (P.sim n x rS)).bind fun tr ↦ zkHybDistMid P N n (x, tr)) id)
      (eventProb ((zkRunTranscript (P.pro n x)).bind fun tr ↦ zkHybDistMid P N n (x, tr)) id)
      (eventProb (((FinDist.uniform (BitString (P.simRandLen n))).bind fun rS ↦
        FinDist.pure (P.sim n x rS)).bind fun tr ↦ zkHybDistNext P N n (x, tr)) id)
    rw [abs_sub_comm (eventProb ((zkRunTranscript (P.pro n x)).bind fun tr ↦
      zkHybDistMid P N n (x, tr)) id)] at htri
    linarith
  rw [hsim_mid, hsim_next, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 ^ zkRoundBits P n : ℝ))] at hdiff_sim
  have h2pow_pos : (0 : ℝ) < 2 ^ zkRoundBits P n := by positivity
  have h2r_lt : (2 ^ zkRoundBits P n : ℝ) < 2 * (P.r n : ℝ) := by
    exact_mod_cast pow_clog_two_lt_two_mul (P.r_pos n)
  have hε_nonneg : 0 ≤ εzk n := le_trans (abs_nonneg _) hzk1
  calc |∑ k : Fin (P.r n), (eventProb (zkHybridMid P N n x k.1 k.2) (P.ver n x) -
          eventProb (zkHybrid P N n x (k.1 + 1)) (P.ver n x))|
      = (2 ^ zkRoundBits P n : ℝ) * ((1 / (2 ^ zkRoundBits P n : ℝ)) *
          |∑ k : Fin (P.r n), (eventProb (zkHybridMid P N n x k.1 k.2) (P.ver n x) -
            eventProb (zkHybrid P N n x (k.1 + 1)) (P.ver n x))|) := by
        field_simp [h2pow_pos.ne']
    _ ≤ (2 ^ zkRoundBits P n : ℝ) * (2 * εzk n) :=
        mul_le_mul_of_nonneg_left hdiff_sim h2pow_pos.le
    _ ≤ (2 * (P.r n : ℝ)) * (2 * εzk n) :=
        mul_le_mul_of_nonneg_right h2r_lt.le (by positivity)
    _ = 4 * (P.r n : ℝ) * εzk n := by ring

/-- Main hybrid bound (`clm_zk_hyb_main`): `|Pr[Ver(H_0)=1] - Pr[Ver(H_r)=1]|` is at most
`2 * r(n)^2 * δ + 4 * r(n) * ε_zk(n)` for sufficiently large `n`. -/
lemma clm_zk_hyb_main {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PublicCoinZKProtocol M L εc εs εzk)
    (N : ∀ n, BitString n → BitString ((zkSampler P).mOut n) →
      FinDist (BitString ((zkSampler P).mIn n)))
    (hN : M.IsNonUniformPPT (fun n (q : BitString n × BitString ((zkSampler P).mOut n)) ↦
      N n q.1 q.2)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ x : BitString n, L n x = true → ∀ {δ : ℝ},
      statDist (samplerRealPair (zkSampler P) n x)
        (samplerExtrapPair (zkSampler P) N n x) ≤ δ →
      |eventProb (zkHybrid P N n x 0) (P.ver n x) -
        eventProb (zkHybrid P N n x (P.r n)) (P.ver n x)| ≤
        2 * (P.r n : ℝ) ^ 2 * δ + 4 * (P.r n : ℝ) * εzk n := by
  obtain ⟨n₀, hn₀⟩ := clm_zk_hyb_2 P N hN
  refine ⟨n₀, fun n hn x hx δ hδ ↦ ?_⟩
  have htele :
      eventProb (zkHybrid P N n x 0) (P.ver n x) -
        eventProb (zkHybrid P N n x (P.r n)) (P.ver n x) =
      ∑ k : Fin (P.r n), (eventProb (zkHybrid P N n x k.1) (P.ver n x) -
        eventProb (zkHybrid P N n x (k.1 + 1)) (P.ver n x)) := by
    have hrange : ∀ m : ℕ,
        eventProb (zkHybrid P N n x 0) (P.ver n x) -
          eventProb (zkHybrid P N n x m) (P.ver n x) =
        ∑ k ∈ Finset.range m, (eventProb (zkHybrid P N n x k) (P.ver n x) -
          eventProb (zkHybrid P N n x (k + 1)) (P.ver n x)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ← ih]; ring
    rw [hrange (P.r n), Fin.sum_univ_eq_sum_range
      (fun k ↦ eventProb (zkHybrid P N n x k) (P.ver n x) -
        eventProb (zkHybrid P N n x (k + 1)) (P.ver n x)) (P.r n)]
  have hsplit_sum :
      ∑ k : Fin (P.r n), (eventProb (zkHybrid P N n x k.1) (P.ver n x) -
        eventProb (zkHybrid P N n x (k.1 + 1)) (P.ver n x)) =
      (∑ k : Fin (P.r n), (eventProb (zkHybrid P N n x k.1) (P.ver n x) -
        eventProb (zkHybridMid P N n x k.1 k.2) (P.ver n x))) +
      (∑ k : Fin (P.r n), (eventProb (zkHybridMid P N n x k.1 k.2) (P.ver n x) -
        eventProb (zkHybrid P N n x (k.1 + 1)) (P.ver n x))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have h1 : |∑ k : Fin (P.r n), (eventProb (zkHybrid P N n x k.1) (P.ver n x) -
      eventProb (zkHybridMid P N n x k.1 k.2) (P.ver n x))| ≤
      2 * (P.r n : ℝ) ^ 2 * δ := by
    calc |∑ k : Fin (P.r n), (eventProb (zkHybrid P N n x k.1) (P.ver n x) -
          eventProb (zkHybridMid P N n x k.1 k.2) (P.ver n x))|
        ≤ ∑ k : Fin (P.r n), |eventProb (zkHybrid P N n x k.1) (P.ver n x) -
            eventProb (zkHybridMid P N n x k.1 k.2) (P.ver n x)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin (P.r n), (2 * (P.r n : ℝ) * δ) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact le_trans (abs_eventProb_sub_le_statDist _ _ _) (clm_zk_hyb_1 P N n x hδ k.1 k.2)
      _ = 2 * (P.r n : ℝ) ^ 2 * δ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have h2 := hn₀ n hn x hx
  rw [htele, hsplit_sum]
  exact le_trans (abs_add_le _ _) (add_le_add h1 h2)

/-- Inductive telescoping (`zk_inductive_telescoping`): relates `zkDecider` directly to
`⟨P, V⟩(x)` on `x ∈ L`. -/
theorem zk_inductive_telescoping {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PublicCoinZKProtocol M L εc εs εzk)
    (N : ∀ n, BitString n → BitString ((zkSampler P).mOut n) →
      FinDist (BitString ((zkSampler P).mIn n)))
    (hN : M.IsNonUniformPPT (fun n (q : BitString n × BitString ((zkSampler P).mOut n)) ↦
      N n q.1 q.2)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ x : BitString n, L n x = true → ∀ {δ : ℝ},
      statDist (samplerRealPair (zkSampler P) n x)
        (samplerExtrapPair (zkSampler P) N n x) ≤ δ →
      |eventProb (zkDecider P N n x) id -
        eventProb (zkRunTranscript (P.pro n x)) (P.ver n x)| ≤
        2 * (P.r n : ℝ) ^ 2 * δ + (4 * (P.r n : ℝ) + 1) * εzk n := by
  obtain ⟨n₁, hn₁⟩ := clm_zk_hyb_main P N hN
  let D_ver : ∀ n, BitString n × ZKTrans (P.r n) (P.msgLen n) (P.chalLen n) → FinDist Bool :=
    fun n q ↦ FinDist.pure (P.ver n q.1 q.2)
  have hD_ver : M.IsNonUniformPPT D_ver := M.uniform_to_nonuniform (M.det_to_uniform P.ver_det)
  obtain ⟨n₂, hn₂⟩ := P.zeroKnowledge D_ver hD_ver
  refine ⟨max n₁ n₂, fun n hn x hx δ hδ ↦ ?_⟩
  have hmain := hn₁ n (le_trans (le_max_left _ _) hn) x hx hδ
  have hzk := hn₂ n (le_trans (le_max_right _ _) hn) x hx
  have hdec : eventProb (zkDecider P N n x) id =
      eventProb (zkHybrid P N n x 0) (P.ver n x) := by
    rw [zkHybrid_zero]
    simp only [zkDecider, eventProb_bind, eventProb_pure, id_eq]
    simp [eventProb]
  have hsim_ver : eventProb ((FinDist.uniform (BitString (P.simRandLen n))).bind fun rS ↦
      D_ver n (x, P.sim n x rS)) id =
      eventProb (zkHybrid P N n x (P.r n)) (P.ver n x) := by
    rw [zkHybrid_rounds]
    simp only [D_ver, eventProb_bind, eventProb_pure, id_eq]
  have hpro_ver : eventProb ((zkRunTranscript (P.pro n x)).bind fun tr ↦ D_ver n (x, tr)) id =
      eventProb (zkRunTranscript (P.pro n x)) (P.ver n x) := by
    simp only [D_ver, eventProb_bind, eventProb_pure, id_eq]
    simp [eventProb]
  rw [hsim_ver, hpro_ver] at hzk
  rw [hdec]
  have htri := abs_sub_le
    (eventProb (zkHybrid P N n x 0) (P.ver n x))
    (eventProb (zkHybrid P N n x (P.r n)) (P.ver n x))
    (eventProb (zkRunTranscript (P.pro n x)) (P.ver n x))
  linarith

/-- Completeness and soundness of `zkDecider` (`lem_zk_p_tilde_good`). -/
lemma lem_zk_p_tilde_good {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PublicCoinZKProtocol M L εc εs εzk)
    (N : ∀ n, BitString n → BitString ((zkSampler P).mOut n) →
      FinDist (BitString ((zkSampler P).mIn n)))
    (hN : M.IsNonUniformPPT (fun n (q : BitString n × BitString ((zkSampler P).mOut n)) ↦
      N n q.1 q.2)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (∀ x : BitString n, L n x = true → ∀ {δ : ℝ},
        statDist (samplerRealPair (zkSampler P) n x)
          (samplerExtrapPair (zkSampler P) N n x) ≤ δ →
        1 - εc n - (4 * (P.r n : ℝ) + 1) * εzk n - 2 * (P.r n : ℝ) ^ 2 * δ ≤
          eventProb (zkDecider P N n x) id) ∧
      (∀ x : BitString n, L n x = false → eventProb (zkDecider P N n x) id ≤ εs n) := by
  obtain ⟨n₁, hn₁⟩ := zk_inductive_telescoping P N hN
  obtain ⟨n₂, hn₂⟩ := P.soundness (zkProverTilde P N) (zkProverTilde_isNonUniformPPT P N hN)
  refine ⟨max n₁ n₂, fun n hn ↦ ⟨fun x hx δ hδ ↦ ?_, fun x hx ↦ ?_⟩⟩
  · have hcomp := P.completeness n x hx
    have htele := hn₁ n (le_trans (le_max_left _ _) hn) x hx hδ
    linarith [abs_sub_le_iff.mp htele]
  · have hsnd := hn₂ n (le_trans (le_max_right _ _) hn) x hx
    have hdec : eventProb (zkDecider P N n x) id =
        eventProb (zkRunTranscript (zkProverTilde P N n x)) (P.ver n x) := by
      simp only [zkDecider, eventProb_bind, eventProb_pure, id_eq]
      simp [eventProb]
    rw [hdec]
    exact hsnd

/-- Worst-case theorem for public-coin ZK (`thm_zk_to_owf_wc`): if `L ∉ ioP/poly` has a
public-coin `(ε_c, ε_s, ε_zk)`-ZK argument with `ε_c + ε_s + (4 * r + 1) * ε_zk <_n 1`,
then `zkSampler P` is NOT infinitely-often uniformly extrapolatable (`¬ IoUE M (zkSampler P)`). -/
theorem thm_zk_to_owf_wc {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PublicCoinZKProtocol M L εc εs εzk)
    (hL : ¬ M.InIoPpoly L)
    (hgap : NoticeablyLt (fun n ↦ εc n + εs n + (4 * (P.r n : ℝ) + 1) * εzk n) (fun _ ↦ 1)) :
    ¬ IoUE M := by
  intro hioue
  obtain ⟨p, hp_poly, hp_pos, n₀, hn₀⟩ := hgap
  let q : ℕ → ℝ := fun n ↦ 4 * (P.r n : ℝ) ^ 2 * p n + 1
  have hq_poly : PolyBounded q := by
    have hr2 : PolyBounded (fun n ↦ (P.r n : ℝ) ^ 2) := by
      have h := P.r_poly.mul P.r_poly (fun n ↦ Nat.cast_nonneg _) (fun n ↦ Nat.cast_nonneg _)
      simpa [sq] using h
    have h4r2p : PolyBounded (fun n ↦ 4 * ((P.r n : ℝ) ^ 2 * p n)) :=
      (hr2.mul hp_poly (fun _ ↦ sq_nonneg _) (fun n ↦ (hp_pos n).le)).const_mul (by norm_num)
    obtain ⟨C, hC, d, hb⟩ := h4r2p
    refine ⟨C + 1, by linarith, d, fun n ↦ ?_⟩
    have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ d := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    calc q n = 4 * ((P.r n : ℝ) ^ 2 * p n) + 1 := by ring
      _ ≤ C * ((n : ℝ) + 1) ^ d + 1 * ((n : ℝ) + 1) ^ d := by linarith [hb n]
      _ = (C + 1) * ((n : ℝ) + 1) ^ d := by ring
  have hq_pos : ∀ n, 0 < q n := fun n ↦ by
    have hp0 := (hp_pos n).le
    have hnonneg : 0 ≤ 4 * (P.r n : ℝ) ^ 2 * p n := by positivity
    linarith
  obtain ⟨N, hN, hn₁⟩ := hioue (zkSampler P) q hq_poly hq_pos
  obtain ⟨n₂, hn₂⟩ := lem_zk_p_tilde_good P N hN
  apply hL
  refine M.ioBPPpoly_subset_ioPpoly L ⟨zkDecider P N, zkDecider_isNonUniformPPT P N hN,
    fun n ↦ 1 - εc n - (4 * (P.r n : ℝ) + 1) * εzk n - 2 * (P.r n : ℝ) ^ 2 / q n,
    εs, fun n ↦ 2 * p n, hp_poly.const_mul (by norm_num),
    fun n ↦ by have hp0 := hp_pos n; positivity, fun m ↦ ?_⟩
  obtain ⟨n, hn_ge, hn_sd⟩ := hn₁ (max m (max n₀ n₂))
  refine ⟨n, le_trans (le_max_left _ _) hn_ge, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · have hδ : statDist (samplerRealPair (zkSampler P) n x)
        (samplerExtrapPair (zkSampler P) N n x) ≤ 1 / q n :=
      hn_sd x
    have hgood := (hn₂ n (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) hn_ge))).1 x hx hδ
    have hdec : (zkDecider P N n x).prob true = eventProb (zkDecider P N n x) id := by
      simp [eventProb]
    rw [hdec]
    simpa [div_eq_mul_inv] using hgood
  · have hsnd := (hn₂ n (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) hn_ge))).2 x hx
    have hdec : (zkDecider P N n x).prob true = eventProb (zkDecider P N n x) id := by
      simp [eventProb]
    rw [hdec]
    exact hsnd
  · have hgap_n := hn₀ n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn_ge))
    have h2r2 : 2 * (P.r n : ℝ) ^ 2 / q n ≤ 1 / (2 * p n) := by
      rw [div_le_div_iff₀ (hq_pos n) (by have hp0 := hp_pos n; positivity)]
      have hp_pos_n := hp_pos n
      dsimp only [q]
      nlinarith
    dsimp only at hgap_n ⊢
    have hhalf : 1 / (2 * p n) + 1 / (2 * p n) = 1 / p n := by
      field_simp [(hp_pos n).ne']; ring
    linarith

/-- Corollary 11 (`cor_zk_to_owf`): if `L ∉ ioP/poly` has a public-coin `(ε_c, ε_s, ε_zk)`-ZK
argument with negligible `ε_zk` and `ε_c + ε_s <_n 1`, then one-way functions exist. -/
theorem cor_zk_to_owf {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (B : CryptoBridges M)
    (hdti : ∀ L', M.InNP L' → HasDTIReduction M L')
    (P : PublicCoinZKProtocol M L εc εs εzk)
    (hL : ¬ M.InIoPpoly L)
    (hzk : Negligible εzk)
    (hgap : NoticeablyLt (fun n ↦ εc n + εs n) (fun _ ↦ 1)) :
    OWFExists M := by
  obtain ⟨p, hp_poly, hp_pos, n₀, hn₀⟩ := hgap
  let p' : ℕ → ℝ := fun n ↦ 2 * (4 * (P.r n : ℝ) + 1) * p n
  have hp'_poly : PolyBounded p' := by
    obtain ⟨Cr, hCr, dr, hrb⟩ := P.r_poly
    have h4r1 : PolyBounded (fun n ↦ 4 * (P.r n : ℝ) + 1) := by
      refine ⟨4 * Cr + 1, by linarith, dr, fun n ↦ ?_⟩
      have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ dr :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith [hrb n]
    have hmul_poly : PolyBounded (fun n ↦ (4 * (P.r n : ℝ) + 1) * p n) :=
      h4r1.mul hp_poly (fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) (P.r n)])
        (fun n ↦ (hp_pos n).le)
    have h2 : PolyBounded (fun n ↦ 2 * ((4 * (P.r n : ℝ) + 1) * p n)) :=
      hmul_poly.const_mul (by norm_num : (0 : ℝ) < 2)
    simpa [p', mul_assoc] using h2
  have hp'_pos : ∀ n, 0 < p' n := fun n ↦ by have hp0 := hp_pos n; positivity
  obtain ⟨n₁, hn₁⟩ := hzk p' hp'_poly hp'_pos
  have hgap' : NoticeablyLt (fun n ↦ εc n + εs n + (4 * (P.r n : ℝ) + 1) * εzk n)
      (fun _ ↦ 1) := by
    refine ⟨fun n ↦ 2 * p n, hp_poly.const_mul (by norm_num),
      fun n ↦ by have hp0 := hp_pos n; positivity, max n₀ n₁, fun n hn ↦ ?_⟩
    have h1 := hn₀ n (le_trans (le_max_left _ _) hn)
    have h2 := hn₁ n (le_trans (le_max_right _ _) hn)
    have hmul : (4 * (P.r n : ℝ) + 1) * εzk n < 1 / (2 * p n) := by
      have hpos : 0 < 4 * (P.r n : ℝ) + 1 := by positivity
      calc (4 * (P.r n : ℝ) + 1) * εzk n
          < (4 * (P.r n : ℝ) + 1) * (1 / p' n) := mul_lt_mul_of_pos_left h2 hpos
        _ = 1 / (2 * p n) := by
          dsimp only [p']; field_simp [hpos.ne', (hp_pos n).ne']
    dsimp only at h1 ⊢
    have hhalf : 1 / (2 * p n) + 1 / (2 * p n) = 1 / p n := by
      field_simp [(hp_pos n).ne']; ring
    linarith
  have hnot : ¬ IoUE M := thm_zk_to_owf_wc P hL hgap'
  have hai : AiOWFExists M := by
    by_contra h
    exact hnot (B.impLev_ioue h)
  exact B.lmp_aiowf_dti_to_owf hai hdti

end

end Papers.arxiv_2602_17651
