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

public import Papers.arxiv_2602_17651.NIZKToOWF
public import Papers.arxiv_2602_17651.ZKToOWFReduction

/-!
# Error Amplification and Private-Coin to Public-Coin Reduction (Sections 3.1, 4.1, and 5)

This module formalizes:
- Corollary `cor:nizk-amp-stat` (`cor_nizk_amp_stat`): statistical NIZK amplification / OWF
  consequence when `ε_c + ε_s <_n 1` and `ε_zk` is negligible.
- Corollary `cor:zk-amp-stat` (`cor_zk_amp_stat`): statistical public-coin ZK amplification / OWF
  consequence when `ε_c + ε_s <_n 1` and `ε_zk` is negligible.
- Section 5 (`PrivateCoinZKProtocol`, `privHybrid1`, `privHybrid2`, `privHybrid3`,
  `thm_private_to_public`, `cor_private_to_public`): reduction from private-coin zero-knowledge
  arguments to distributionally/auxiliary-input one-way functions and standard one-way functions via
  three hybrids.
-/

namespace Papers.arxiv_2602_17651

public section

/-- Adding a negligible function to the left-hand side preserves `NoticeablyLt`. -/
lemma noticeablyLt_add_negligible {f g eps : ℕ → ℝ}
    (hfg : NoticeablyLt f g) (heps : Negligible eps) :
    NoticeablyLt (fun n ↦ f n + eps n) g := by
  obtain ⟨p, hp_poly, hp_pos, n₀, hn₀⟩ := hfg
  have h2p_poly : PolyBounded (fun n ↦ 2 * p n) := hp_poly.const_mul (by norm_num)
  have h2p_pos : ∀ n, 0 < 2 * p n := fun n ↦ by have := hp_pos n; positivity
  obtain ⟨n₁, hn₁⟩ := heps (fun n ↦ 2 * p n) h2p_poly h2p_pos
  refine ⟨fun n ↦ 2 * p n, h2p_poly, h2p_pos, max n₀ n₁, fun n hn ↦ ?_⟩
  have h1 := hn₀ n (le_trans (le_max_left _ _) hn)
  have h2 := hn₁ n (le_trans (le_max_right _ _) hn)
  have hhalf : 1 / (2 * p n) + 1 / (2 * p n) = 1 / p n := by
    field_simp [(hp_pos n).ne']; ring
  dsimp only at h1 ⊢
  linarith

/-- **Corollary (`cor:nizk-amp-stat`)**: If `NP ⊈ ioP/poly`, every `L ∈ NP` has a statistical
NIZK argument (`ε_zk` negligible, `ε_c + ε_s <_n 1`), and every `L ∈ NP` has a
decision-to-inversion reduction, then one-way functions exist. -/
theorem cor_nizk_amp_stat {M : CompModel} (B : CryptoBridges M)
    (hNP_hard : ∃ L : Lang, M.InNP L ∧ ¬ M.InIoPpoly L)
    (hNIZK : ∀ L : Lang, M.InNP L →
      ∃ (εc εs εzk : ℕ → ℝ), Nonempty (NIZKProtocol M L εc εs εzk) ∧
        Negligible εzk ∧ NoticeablyLt (fun n ↦ εc n + εs n) (fun _ ↦ 1))
    (hDTI : ∀ L : Lang, M.InNP L → HasDTIReduction M L) :
    OWFExists M := by
  refine cor_nizk_to_owf B hNP_hard (fun L hL ↦ ?_) hDTI
  obtain ⟨εc, εs, εzk, hP, hzk, hgap⟩ := hNIZK L hL
  exact ⟨εc, εs, εzk, hP, noticeablyLt_add_negligible hgap hzk⟩

/-- **Corollary (`cor:zk-amp-stat`)**: If `NP ⊈ ioP/poly`, every `L ∈ NP` has a statistical
public-coin ZK argument (`ε_zk` negligible, `ε_c + ε_s <_n 1`), and every `L ∈ NP` has a
decision-to-inversion reduction, then one-way functions exist. -/
theorem cor_zk_amp_stat {M : CompModel} (B : CryptoBridges M)
    (hNP_hard : ∃ L : Lang, M.InNP L ∧ ¬ M.InIoPpoly L)
    (hZK : ∀ L : Lang, M.InNP L →
      ∃ (εc εs εzk : ℕ → ℝ), Nonempty (PublicCoinZKProtocol M L εc εs εzk) ∧
        Negligible εzk ∧ NoticeablyLt (fun n ↦ εc n + εs n) (fun _ ↦ 1))
    (hDTI : ∀ L : Lang, M.InNP L → HasDTIReduction M L) :
    OWFExists M := by
  obtain ⟨L, hL_NP, hL_not⟩ := hNP_hard
  obtain ⟨εc, εs, εzk, ⟨P⟩, hzk, hgap⟩ := hZK L hL_NP
  exact cor_zk_to_owf B hDTI P hL_not hzk hgap

/-- Empty transcript with all-false prover and verifier messages. -/
@[expose] def privEmptyTrans (r msgLen chalLen : ℕ) : ZKTrans r msgLen chalLen :=
  (fun _ _ ↦ false, fun _ _ ↦ false)

/-- A private-coin `r(n)`-round interactive zero-knowledge argument `(P, V)` for `L`. -/
structure PrivateCoinZKProtocol (M : CompModel) (L : Lang) (εc εs εzk : ℕ → ℝ) where
  /-- Number of rounds `r(n)`. -/
  r : ℕ → ℕ
  /-- At least 1 round. -/
  r_pos : ∀ n, 0 < r n
  /-- Round count is polynomially bounded. -/
  r_poly : PolyBounded (fun n ↦ (r n : ℝ))
  /-- Prover message length per round. -/
  msgLen : ℕ → ℕ
  /-- Verifier challenge length per round. -/
  chalLen : ℕ → ℕ
  /-- Verifier private randomness length. -/
  verRandLen : ℕ → ℕ
  /-- Simulator randomness length. -/
  simRandLen : ℕ → ℕ
  /-- `msgLen` is polynomially bounded. -/
  msgLen_poly : PolyBounded (fun n ↦ (msgLen n : ℝ))
  /-- `chalLen` is polynomially bounded. -/
  chalLen_poly : PolyBounded (fun n ↦ (chalLen n : ℝ))
  /-- `verRandLen` is polynomially bounded. -/
  verRandLen_poly : PolyBounded (fun n ↦ (verRandLen n : ℝ))
  /-- `simRandLen` is polynomially bounded. -/
  simRandLen_poly : PolyBounded (fun n ↦ (simRandLen n : ℝ))
  /-- Honest prover's next-message distribution. -/
  pro : ∀ n, BitString n → Fin (r n) → ZKTrans (r n) (msgLen n) (chalLen n) →
    FinDist (BitString (msgLen n))
  /-- Private-coin verifier's deterministic next-message function given `r_V`. -/
  verMsg : ∀ n, BitString n → BitString (verRandLen n) → Fin (r n) →
    ZKTrans (r n) (msgLen n) (chalLen n) → BitString (chalLen n)
  /-- `verMsg` is uniformly polynomial-time computable. -/
  verMsg_uniform : M.IsUniformDet (fun n (q : (BitString n × BitString (verRandLen n)) ×
    Fin (r n) × ZKTrans (r n) (msgLen n) (chalLen n)) ↦
    verMsg n q.1.1 q.1.2 q.2.1 q.2.2)
  /-- Private-coin verifier's final decision predicate given `r_V` and transcript. -/
  verDec : ∀ n, BitString n → BitString (verRandLen n) →
    ZKTrans (r n) (msgLen n) (chalLen n) → Bool
  /-- `verDec` is uniformly polynomial-time computable. -/
  verDec_uniform : M.IsUniformDet (fun n (q : (BitString n × BitString (verRandLen n)) ×
    ZKTrans (r n) (msgLen n) (chalLen n)) ↦ verDec n q.1.1 q.1.2 q.2)
  /-- Simulator `Sim(x; r_S)` producing a simulated transcript. -/
  sim : ∀ n, BitString n → BitString (simRandLen n) → ZKTrans (r n) (msgLen n) (chalLen n)
  /-- `sim` is uniformly polynomial-time computable. -/
  sim_uniform : M.IsUniformDet (fun n (p : BitString n × BitString (simRandLen n)) ↦
    sim n p.1 p.2)
  /-- Packed challenge vector of length `r(n) * chalLen(n)` extracted from a transcript. -/
  chalPack : ∀ n, ZKTrans (r n) (msgLen n) (chalLen n) → BitString (r n * chalLen n)
  /-- `chalPack` is uniformly polynomial-time computable. -/
  chalPack_uniform : M.IsUniformDet chalPack
  /-- Completeness on `x ∈ L`. -/
  completeness : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ x : BitString n, L n x = true →
    1 - εc n ≤ eventProb ((FinDist.uniform (BitString (verRandLen n))).bind fun rV ↦
      (Fin.foldl (r n) (fun acc j ↦
        acc.bind fun tr ↦
          (pro n x j tr).bind fun a ↦
            let tr' := (Function.update tr.1 j a,
              Function.update tr.2 j (verMsg n x rV j tr))
            FinDist.pure tr') (FinDist.pure (privEmptyTrans (r n) (msgLen n) (chalLen n)))).bind
        fun tr ↦ FinDist.pure (verDec n x rV tr)) id
  /-- Soundness against all non-uniform PPT cheating provers on `x ∉ L`. -/
  soundness : ∀ (Pstar : ∀ n, BitString n → Fin (r n) →
      ZKTrans (r n) (msgLen n) (chalLen n) → FinDist (BitString (msgLen n))),
    M.IsNonUniformPPT (fun n (q : BitString n × Fin (r n) ×
      ZKTrans (r n) (msgLen n) (chalLen n)) ↦ Pstar n q.1 q.2.1 q.2.2) →
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ x : BitString n, L n x = false →
      eventProb ((FinDist.uniform (BitString (verRandLen n))).bind fun rV ↦
        (Fin.foldl (r n) (fun acc j ↦
          acc.bind fun tr ↦
            (Pstar n x j tr).bind fun a ↦
              let tr' := (Function.update tr.1 j a,
                Function.update tr.2 j (verMsg n x rV j tr))
              FinDist.pure tr') (FinDist.pure (privEmptyTrans (r n) (msgLen n) (chalLen n)))).bind
          fun tr ↦ FinDist.pure (verDec n x rV tr)) id ≤ εs n
  /-- Computational/statistical zero-knowledge on `x ∈ L`. -/
  zeroKnowledge : ∀ (D : ∀ n, BitString n × ZKTrans (r n) (msgLen n) (chalLen n) → FinDist Bool),
    M.IsNonUniformPPT D →
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ x : BitString n, L n x = true →
      |eventProb ((FinDist.uniform (BitString (simRandLen n))).bind fun rS ↦
          D n (x, sim n x rS)) id -
       eventProb ((FinDist.uniform (BitString (verRandLen n))).bind fun rV ↦
          (Fin.foldl (r n) (fun acc j ↦
            acc.bind fun tr ↦
              (pro n x j tr).bind fun a ↦
                let tr' := (Function.update tr.1 j a,
                  Function.update tr.2 j (verMsg n x rV j tr))
                FinDist.pure tr') (FinDist.pure (privEmptyTrans (r n) (msgLen n) (chalLen n)))).bind
            fun tr ↦ D n (x, tr)) id| ≤ εzk n

/-- **Hybrid 1** (`privHybrid1`): honest `(P, V)` interaction transcript distribution. -/
@[expose] noncomputable def privHybrid1 {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PrivateCoinZKProtocol M L εc εs εzk) (n : ℕ) (x : BitString n) :
    FinDist (ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) :=
  (FinDist.uniform (BitString (P.verRandLen n))).bind fun rV ↦
    Fin.foldl (P.r n) (fun acc j ↦
      acc.bind fun tr ↦
        (P.pro n x j tr).bind fun a ↦
          FinDist.pure (Function.update tr.1 j a,
            Function.update tr.2 j (P.verMsg n x rV j tr)))
      (FinDist.pure (privEmptyTrans (P.r n) (P.msgLen n) (P.chalLen n)))

/-- **Hybrid 2** (`privHybrid2`): simulator `P.sim(x; r_S)` transcript distribution. -/
@[expose] noncomputable def privHybrid2 {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PrivateCoinZKProtocol M L εc εs εzk) (n : ℕ) (x : BitString n) :
    FinDist (ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) :=
  (FinDist.uniform (BitString (P.simRandLen n))).bind fun rS ↦
    FinDist.pure (P.sim n x rS)

/-- Auxiliary-input sampler for the private-coin verifier's challenge vector from `P.sim`. -/
@[expose] noncomputable def privChalSampler {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PrivateCoinZKProtocol M L εc εs εzk) : Sampler M where
  mIn := P.simRandLen
  mOut := fun n ↦ P.r n * P.chalLen n
  hmIn := P.simRandLen_poly
  hmOut := by
    simpa [Nat.cast_mul] using
      P.r_poly.mul P.chalLen_poly (fun n ↦ Nat.cast_nonneg _) (fun n ↦ Nat.cast_nonneg _)
  eval := fun n x rS ↦ P.chalPack n (P.sim n x rS)
  isUniform := M.det_comp P.sim_uniform P.chalPack_uniform

/-- **Hybrid 3** (`privHybrid3`): extrapolated transcript distribution produced by an extrapolator
`N` for `privChalSampler P`. -/
@[expose] noncomputable def privHybrid3 {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PrivateCoinZKProtocol M L εc εs εzk)
    (N : ∀ n, BitString n → BitString ((privChalSampler P).mOut n) →
      FinDist (BitString ((privChalSampler P).mIn n)))
    (n : ℕ) (x : BitString n) :
    FinDist (ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) :=
  (samplerExtrapPair (privChalSampler P) N n x).bind fun p ↦
    FinDist.pure (P.sim n x p.1)

/-- Hybrid 1 and Hybrid 2 are `ε_zk`-computationally indistinguishable on `x ∈ L`. -/
theorem privHybrid1_vs_2 {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PrivateCoinZKProtocol M L εc εs εzk)
    (D : ∀ n, BitString n × ZKTrans (P.r n) (P.msgLen n) (P.chalLen n) → FinDist Bool)
    (hD : M.IsNonUniformPPT D) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ x : BitString n, L n x = true →
      |eventProb ((privHybrid2 P n x).bind fun tr ↦ D n (x, tr)) id -
       eventProb ((privHybrid1 P n x).bind fun tr ↦ D n (x, tr)) id| ≤ εzk n := by
  obtain ⟨n₀, hn₀⟩ := P.zeroKnowledge D hD
  refine ⟨n₀, fun n hn x hx ↦ ?_⟩
  have h2 : (privHybrid2 P n x).bind (fun tr ↦ D n (x, tr)) =
      (FinDist.uniform (BitString (P.simRandLen n))).bind fun rS ↦ D n (x, P.sim n x rS) := by
    dsimp only [privHybrid2]
    rw [FinDist.bind_assoc]
    simp_rw [FinDist.pure_bind]
  have h1 : (privHybrid1 P n x).bind (fun tr ↦ D n (x, tr)) =
      (FinDist.uniform (BitString (P.verRandLen n))).bind fun rV ↦
        (Fin.foldl (P.r n) (fun acc j ↦
          acc.bind fun tr ↦
            (P.pro n x j tr).bind fun a ↦
              FinDist.pure (Function.update tr.1 j a,
                Function.update tr.2 j (P.verMsg n x rV j tr)))
          (FinDist.pure (privEmptyTrans (P.r n) (P.msgLen n) (P.chalLen n)))).bind
          fun tr ↦ D n (x, tr) := by
    dsimp only [privHybrid1]
    rw [FinDist.bind_assoc]
  rw [h2, h1]
  exact hn₀ n hn x hx

/-- Hybrid 2 and Hybrid 3 are within the extrapolation statistical distance of `N`. -/
theorem privHybrid2_vs_3 {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PrivateCoinZKProtocol M L εc εs εzk)
    (N : ∀ n, BitString n → BitString ((privChalSampler P).mOut n) →
      FinDist (BitString ((privChalSampler P).mIn n)))
    (n : ℕ) (x : BitString n) :
    statDist (privHybrid2 P n x) (privHybrid3 P N n x) ≤
      statDist (samplerRealPair (privChalSampler P) n x)
        (samplerExtrapPair (privChalSampler P) N n x) := by
  have h2 : privHybrid2 P n x =
      (samplerRealPair (privChalSampler P) n x).bind fun p ↦ FinDist.pure (P.sim n x p.1) := by
    dsimp only [privHybrid2, samplerRealPair]
    rw [FinDist.bind_assoc]
    simp_rw [FinDist.pure_bind]
    rfl
  rw [h2]
  exact statDist_bind_le (samplerRealPair (privChalSampler P) n x)
    (samplerExtrapPair (privChalSampler P) N n x) (fun p ↦ FinDist.pure (P.sim n x p.1))

/-- **Theorem (`thm:private-to-public`)**: Given a private-coin ZK argument `P` for `L` and any
polynomial `q > 0`, either auxiliary-input one-way functions exist (`AiOWFExists M`), or
`privChalSampler P` admits a non-uniform PPT extrapolator `N` such that `privHybrid1` is
`ε_zk`-indistinguishable from `privHybrid2` on `L` and `privHybrid2` is within `1 / q(n)`
statistical distance of `privHybrid3` on infinitely many `n`. -/
theorem thm_private_to_public {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (B : CryptoBridges M)
    (P : PrivateCoinZKProtocol M L εc εs εzk)
    (q : ℕ → ℝ) (hq_poly : PolyBounded q) (hq_pos : ∀ n, 0 < q n) :
    AiOWFExists M ∨
      ∃ N : ∀ n, BitString n → BitString ((privChalSampler P).mOut n) →
        FinDist (BitString ((privChalSampler P).mIn n)),
        M.IsNonUniformPPT (fun n (p : BitString n × BitString ((privChalSampler P).mOut n)) ↦
          N n p.1 p.2) ∧
        (∀ D, M.IsNonUniformPPT D → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ x : BitString n, L n x = true →
          |eventProb ((privHybrid2 P n x).bind fun tr ↦ D n (x, tr)) id -
           eventProb ((privHybrid1 P n x).bind fun tr ↦ D n (x, tr)) id| ≤ εzk n) ∧
        (∀ n₀ : ℕ, ∃ n ≥ n₀, ∀ x : BitString n,
          statDist (privHybrid2 P n x) (privHybrid3 P N n x) ≤ 1 / q n) := by
  by_cases hai : AiOWFExists M
  · exact Or.inl hai
  · right
    have hioue : IoUE M := B.impLev_ioue hai
    obtain ⟨N, hN, hn⟩ := hioue (privChalSampler P) q hq_poly hq_pos
    refine ⟨N, hN, fun D hD ↦ privHybrid1_vs_2 P D hD, fun n₀ ↦ ?_⟩
    obtain ⟨n, hn_ge, hδ⟩ := hn n₀
    refine ⟨n, hn_ge, fun x ↦ le_trans (privHybrid2_vs_3 P N n x) (hδ x)⟩

/-- **Corollary (`cor:private-to-public`)**: If `NP ⊈ ioP/poly`, `NP` has decision-to-inversion
reductions, and any language `L ∈ NP \ ioP/poly` has a private-coin statistical ZK argument whose
public-coin emulation (when `IoUE M` holds) yields a public-coin statistical ZK argument, then
one-way functions exist. -/
theorem cor_private_to_public {M : CompModel} (B : CryptoBridges M)
    (hNP_hard : ∃ L : Lang, M.InNP L ∧ ¬ M.InIoPpoly L)
    (hPrivToPub : ∀ L : Lang, M.InNP L → ¬ M.InIoPpoly L →
      IoUE M →
      ∃ (εc εs εzk : ℕ → ℝ), Nonempty (PublicCoinZKProtocol M L εc εs εzk) ∧
        Negligible εzk ∧ NoticeablyLt (fun n ↦ εc n + εs n) (fun _ ↦ 1))
    (hDTI : ∀ L : Lang, M.InNP L → HasDTIReduction M L) :
    OWFExists M := by
  by_cases hai : AiOWFExists M
  · exact B.lmp_aiowf_dti_to_owf hai hDTI
  · have hioue : IoUE M := B.impLev_ioue hai
    obtain ⟨L, hL_NP, hL_not⟩ := hNP_hard
    obtain ⟨εc, εs, εzk, ⟨P⟩, hzk, hgap⟩ := hPrivToPub L hL_NP hL_not hioue
    exact cor_zk_to_owf B hDTI P hL_not hzk hgap

end

end Papers.arxiv_2602_17651
