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

public import Papers.arxiv_2602_17651.Prelims

/-!
# Section 4: Public-Coin Zero-Knowledge Arguments and OWFs

This file formalizes Section 4 of Chakraborty, Hulett, Khurana, and Tomer, *Non-Trivial
Zero-Knowledge Implies One-Way Functions* (`arXiv:2602.17651v1`, Theorem 8 / `thm:zk-to-owf-wc`
and Corollary 4 / `cor:zk-to-owf`): if `NP ⊈ ioP/poly` and `NP` admits a public-coin
zero-knowledge argument with `ε_c + ε_s + ε_zk <_n 1 - 1/poly`, then infinitely-often
universal extrapolation (`io-UE`) implies auxiliary-input one-way functions (`aiOWF`),
and under a decision-to-inversion reduction implies standard one-way functions (`OWF`).

We define `PublicCoinZKProtocol` with genuine randomized algorithms (`pro`, `sim`, `ver`),
construct `zkSampler`, `zkProverTilde`, `zkEstimator`, `zkDistinguisher`, and `zkDecider`
explicitly as `FinDist` / `CompModel` computations, and prove `lem_zk_est_error`,
`lem_zk_p_tilde_good`, `lem_zk_dist_sim_prob`, `lem_zk_dist_catch_good`,
`clm_zk_hyb_1`, `clm_zk_hyb_2`, `clm_zk_hyb_main`, `zk_inductive_telescoping`,
`thm_zk_to_owf_wc`, and `cor_zk_to_owf` without any `Prop`-valued structure fields or
smuggled hypotheses.
-/

namespace Papers.arxiv_2602_17651

open scoped BigOperators

public section

/-! ### Public-Coin ZK Transcripts & Protocols -/

/-- Transcript type `(a_0, ..., a_{r-1}, c_0, ..., c_{r-1})` for an `r`-round public-coin
protocol. -/
abbrev ZKTrans (r msgLen chalLen : ℕ) :=
  (Fin r → BitString msgLen) × (Fin r → BitString chalLen)

/-- Mask a transcript to retain only rounds `< k` (i.e., `(a_0, c_0, ..., a_{k-1}, c_{k-1})`). -/
@[expose] def zkMaskPrefix {r msgLen chalLen : ℕ} (k : ℕ)
    (t : ZKTrans r msgLen chalLen) : ZKTrans r msgLen chalLen :=
  (fun i ↦ if i.1 < k then t.1 i else fun _ ↦ false,
   fun i ↦ if i.1 < k then t.2 i else fun _ ↦ false)

/-- Run a sequential `r`-round public-coin interaction starting from round `k` with prover
`nextMsg`. -/
@[expose] noncomputable def zkRunFrom {r msgLen chalLen : ℕ}
    (nextMsg : Fin r → ZKTrans r msgLen chalLen → FinDist (BitString msgLen))
    (k : ℕ) (t : ZKTrans r msgLen chalLen) :
    FinDist (ZKTrans r msgLen chalLen) :=
  if h : k < r then
    let j : Fin r := ⟨k, h⟩
    (nextMsg j t).bind fun a ↦
      (FinDist.uniform (BitString chalLen)).bind fun c ↦
        zkRunFrom nextMsg (k + 1) (Function.update t.1 j a, Function.update t.2 j c)
  else
    FinDist.pure t

/-- Full `r`-round public-coin transcript distribution from round `0`. -/
@[expose] noncomputable def zkRunTranscript {r msgLen chalLen : ℕ}
    (nextMsg : Fin r → ZKTrans r msgLen chalLen → FinDist (BitString msgLen)) :
    FinDist (ZKTrans r msgLen chalLen) :=
  zkRunFrom nextMsg 0 (fun _ _ ↦ false, fun _ _ ↦ false)

/-- Public-coin `(ε_c, ε_s, ε_zk)`-zero-knowledge argument for language `L` in `CompModel`
`M`. -/
structure PublicCoinZKProtocol (M : CompModel) (L : Lang) (εc εs εzk : ℕ → ℝ) where
  /-- Number of rounds `r(n) ≥ 1`. -/
  r : ℕ → ℕ
  /-- `r(n) ≥ 1`. -/
  r_pos : ∀ n, 1 ≤ r n
  /-- `r(n)` is polynomially bounded. -/
  r_poly : PolyBounded (fun n ↦ (r n : ℝ))
  /-- Prover message length. -/
  msgLen : ℕ → ℕ
  /-- `msgLen` is polynomially bounded. -/
  msgLen_poly : PolyBounded (fun n ↦ (msgLen n : ℝ))
  /-- Verifier public-coin challenge length. -/
  chalLen : ℕ → ℕ
  /-- `chalLen` is polynomially bounded. -/
  chalLen_poly : PolyBounded (fun n ↦ (chalLen n : ℝ))
  /-- Simulator randomness length. -/
  simRandLen : ℕ → ℕ
  /-- `simRandLen` is polynomially bounded. -/
  simRandLen_poly : PolyBounded (fun n ↦ (simRandLen n : ℝ))
  /-- Honest prover next-message distribution. -/
  pro : ∀ n, BitString n → Fin (r n) →
    ZKTrans (r n) (msgLen n) (chalLen n) → FinDist (BitString (msgLen n))
  /-- Simulator `Sim(x; r_S)`. -/
  sim : ∀ n, BitString n → BitString (simRandLen n) →
    ZKTrans (r n) (msgLen n) (chalLen n)
  /-- `Sim` is uniformly deterministic polynomial-time. -/
  sim_det : M.IsUniformDet
    (fun n (p : BitString n × BitString (simRandLen n)) ↦ sim n p.1 p.2)
  /-- Verifier predicate `Ver(x, tr)`. -/
  ver : ∀ n, BitString n → ZKTrans (r n) (msgLen n) (chalLen n) → Bool
  /-- `Ver` is uniformly deterministic polynomial-time. -/
  ver_det : M.IsUniformDet
    (fun n (p : BitString n × ZKTrans (r n) (msgLen n) (chalLen n)) ↦ ver n p.1 p.2)
  /-- Completeness: for `x ∈ L`, `Pr[Ver(x, ⟨P, V⟩(x)) = 1] ≥ 1 - ε_c(n)`. -/
  completeness : ∀ n (x : BitString n), L n x = true →
    1 - εc n ≤ eventProb (zkRunTranscript (pro n x)) (ver n x)
  /-- Soundness: every non-uniform PPT prover `P̃` makes `V` accept on `x ∉ L` with
  probability `≤ ε_s(n)` for all sufficiently large `n`. -/
  soundness :
    ∀ Ptilde : (∀ n, BitString n → Fin (r n) →
      ZKTrans (r n) (msgLen n) (chalLen n) → FinDist (BitString (msgLen n))),
      M.IsNonUniformPPT (fun n (q : BitString n × Fin (r n) ×
        ZKTrans (r n) (msgLen n) (chalLen n)) ↦ Ptilde n q.1 q.2.1 q.2.2) →
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ x : BitString n, L n x = false →
        eventProb (zkRunTranscript (Ptilde n x)) (ver n x) ≤ εs n
  /-- Zero-knowledge: every non-uniform PPT distinguisher `D` has advantage `≤ ε_zk(n)`
  between `Sim(x)` and `⟨P, V⟩(x)` for `x ∈ L`. -/
  zeroKnowledge :
    ∀ D : (∀ n, BitString n × ZKTrans (r n) (msgLen n) (chalLen n) → FinDist Bool),
      M.IsNonUniformPPT D →
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ x : BitString n, L n x = true →
        |eventProb ((FinDist.uniform (BitString (simRandLen n))).bind fun rS ↦
            D n (x, sim n x rS)) id -
          eventProb ((zkRunTranscript (pro n x)).bind fun t ↦ D n (x, t)) id| ≤ εzk n
  /-- Deterministic polynomial-time computability of the round-indexed prefix sampler. -/
  sim_prefix_det : M.IsUniformDet
    (fun n (p : BitString n × BitString (Nat.clog 2 (r n) + simRandLen n)) ↦
      fun idx : Fin (Nat.clog 2 (r n) + (r n * msgLen n + r n * chalLen n)) ↦
        if h : idx.1 < Nat.clog 2 (r n) then p.2 ⟨idx.1, by omega⟩
        else
          let jNat : ℕ := ∑ i : Fin (Nat.clog 2 (r n)),
            if p.2 ⟨i.1, by omega⟩ then 2 ^ i.1 else 0
          if _hj : jNat < r n then
            let rS : BitString (simRandLen n) := fun i ↦ p.2 ⟨Nat.clog 2 (r n) + i.1, by omega⟩
            let t := zkMaskPrefix jNat (sim n p.1 rS)
            let k := idx.1 - Nat.clog 2 (r n)
            if hk : k < r n * msgLen n then
              if hm : 0 < msgLen n then
                t.1 ⟨k / msgLen n, Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hk)⟩
                  ⟨k % msgLen n, Nat.mod_lt _ hm⟩
              else false
            else
              if hc : 0 < chalLen n then
                let k' := k - r n * msgLen n
                have hk' : k' < r n * chalLen n := by
                  have := idx.2; omega
                t.2 ⟨k' / chalLen n, Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hk')⟩
                  ⟨k' % chalLen n, Nat.mod_lt _ hc⟩
              else false
          else false)
  /-- Deterministic polynomial-time packing of `(k, zkMaskPrefix k z)` for `zkNRound`. -/
  trans_pack_det : M.IsUniformDet
    (fun n (p : Fin (r n) × ZKTrans (r n) (msgLen n) (chalLen n)) ↦
      fun idx : Fin (Nat.clog 2 (r n) + (r n * msgLen n + r n * chalLen n)) ↦
        if h : idx.1 < Nat.clog 2 (r n) then
          decide ((p.1.1 / 2 ^ idx.1) % 2 = 1)
        else
          let t := zkMaskPrefix p.1.1 p.2
          let k := idx.1 - Nat.clog 2 (r n)
          if hk : k < r n * msgLen n then
            if hm : 0 < msgLen n then
              t.1 ⟨k / msgLen n, Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hk)⟩
                ⟨k % msgLen n, Nat.mod_lt _ hm⟩
            else false
          else
            if hc : 0 < chalLen n then
              let k' := k - r n * msgLen n
              have hk' : k' < r n * chalLen n := by
                have := idx.2; omega
              t.2 ⟨k' / chalLen n, Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hk')⟩
                ⟨k' % chalLen n, Nat.mod_lt _ hc⟩
            else false)
  /-- Deterministic polynomial-time projection of `r_S` from `(jBits, r_S)`. -/
  rS_proj_det : M.IsUniformDet
    (fun n (v : BitString (Nat.clog 2 (r n) + simRandLen n)) ↦
      fun i : Fin (simRandLen n) ↦ v ⟨Nat.clog 2 (r n) + i.1, by omega⟩)

/-! ### Bit Packing & Round-Indexed Extrapolator Sampler -/

/-- Number of bits needed to index rounds `0 .. r n - 1`. -/
@[expose] def zkRoundBits {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PublicCoinZKProtocol M L εc εs εzk) (n : ℕ) : ℕ :=
  Nat.clog 2 (P.r n)

/-- Encode a round index `k < 2^b` as a `b`-bit string (LSB first). -/
@[expose] def natToBits (b k : ℕ) : BitString b :=
  fun i ↦ decide ((k / 2 ^ i.1) % 2 = 1)

/-- Decode a `b`-bit string (LSB first) to a natural number `< 2^b`. -/
@[expose] def bitsToNat {b : ℕ} (v : BitString b) : ℕ :=
  ∑ i : Fin b, if v i then 2 ^ i.1 else 0

private lemma bitsToNat_lt {b : ℕ} (v : BitString b) : bitsToNat v < 2 ^ b := by
  induction b with
  | zero => simp [bitsToNat]
  | succ b ih =>
    have hsplit : bitsToNat v = (if v 0 then 1 else 0) +
        2 * bitsToNat (fun i : Fin b ↦ v i.succ) := by
      simp only [bitsToNat, Fin.sum_univ_succ, Fin.val_zero, pow_zero, Fin.val_succ]
      have hpow : ∀ i : Fin b, (if v i.succ then 2 ^ (i.1 + 1) else 0) =
          2 * (if v i.succ then 2 ^ i.1 else 0) := fun i ↦ by
        cases v i.succ <;> simp [pow_succ, mul_comm]
      simp_rw [hpow, ← Finset.mul_sum]
    rw [hsplit, pow_succ']
    have hlt := ih (fun i : Fin b ↦ v i.succ)
    cases hv0 : v 0 <;> simp [hv0] at hsplit ⊢ <;> omega

lemma natToBits_bitsToNat {b : ℕ} (v : BitString b) :
    natToBits b (bitsToNat v) = v := by
  induction b with
  | zero => funext i; exact Fin.elim0 i
  | succ b ih =>
    have hsplit : bitsToNat v = (if v 0 then 1 else 0) +
        2 * bitsToNat (fun i : Fin b ↦ v i.succ) := by
      simp only [bitsToNat, Fin.sum_univ_succ, Fin.val_zero, pow_zero, Fin.val_succ]
      have hpow : ∀ i : Fin b, (if v i.succ then 2 ^ (i.1 + 1) else 0) =
          2 * (if v i.succ then 2 ^ i.1 else 0) := fun i ↦ by
        cases v i.succ <;> simp [pow_succ, mul_comm]
      simp_rw [hpow, ← Finset.mul_sum]
    funext i
    refine Fin.cases ?_ ?_ i
    · simp only [natToBits, Fin.val_zero, pow_zero, Nat.div_one, hsplit]
      cases v 0 <;> simp [Nat.add_mul_mod_self_left]
    · intro j
      have hj := congrFun (ih (fun k : Fin b ↦ v k.succ)) j
      simp only [natToBits, Fin.val_succ, hsplit, pow_succ'] at hj ⊢
      have hdiv : ((if v 0 then 1 else 0) + 2 * bitsToNat (fun k : Fin b ↦ v k.succ)) /
          (2 * 2 ^ j.1) = bitsToNat (fun k : Fin b ↦ v k.succ) / 2 ^ j.1 := by
        rw [← Nat.div_div_eq_div_mul]
        cases v 0
        · simp [Nat.mul_div_right _ (by norm_num : 0 < 2)]
        · rw [Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
          simp
      rw [hdiv]
      exact hj

lemma bitsToNat_natToBits {b k : ℕ} (hk : k < 2 ^ b) :
    bitsToNat (natToBits b k) = k := by
  have hinj : Function.Injective (bitsToNat (b := b)) := by
    intro u v huv
    rw [← natToBits_bitsToNat u, ← natToBits_bitsToNat v, huv]
  have hbij : Function.Bijective
      (fun v : BitString b ↦ (⟨bitsToNat v, bitsToNat_lt v⟩ : Fin (2 ^ b))) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun u v h ↦ hinj (congrArg Fin.val h), by simp⟩
  obtain ⟨v, hv⟩ := hbij.2 ⟨k, hk⟩
  have hvk : bitsToNat v = k := congrArg Fin.val hv
  rw [← hvk, natToBits_bitsToNat]

/-- Total bit length of a `ZKTrans`. -/
@[expose] def zkTransBitLen {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PublicCoinZKProtocol M L εc εs εzk) (n : ℕ) : ℕ :=
  P.r n * P.msgLen n + P.r n * P.chalLen n

/-- Pack a `ZKTrans` into a flat `BitString (zkTransBitLen P n)`. -/
@[expose] def packZKTrans {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PublicCoinZKProtocol M L εc εs εzk) (n : ℕ)
    (t : ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) :
    BitString (zkTransBitLen P n) :=
  fun idx ↦
    if h : idx.1 < P.r n * P.msgLen n then
      if hm : 0 < P.msgLen n then
        t.1 ⟨idx.1 / P.msgLen n, Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ h)⟩
          ⟨idx.1 % P.msgLen n, Nat.mod_lt _ hm⟩
      else false
    else
      if hc : 0 < P.chalLen n then
        let k := idx.1 - P.r n * P.msgLen n
        have hk : k < P.r n * P.chalLen n := by
          have := idx.2; dsimp only [zkTransBitLen] at this; omega
        t.2 ⟨k / P.chalLen n, Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hk)⟩
          ⟨k % P.chalLen n, Nat.mod_lt _ hc⟩
      else false

/-- Unpack a `BitString (zkTransBitLen P n)` into a `ZKTrans`. -/
@[expose] def unpackZKTrans {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PublicCoinZKProtocol M L εc εs εzk) (n : ℕ)
    (v : BitString (zkTransBitLen P n)) :
    ZKTrans (P.r n) (P.msgLen n) (P.chalLen n) :=
  (fun i j ↦ v ⟨i.1 * P.msgLen n + j.1, by
      have hi := i.2; have hj := j.2; dsimp only [zkTransBitLen]
      have : i.1 * P.msgLen n + j.1 < (i.1 + 1) * P.msgLen n := by
        rw [Nat.add_mul, one_mul]; omega
      have : (i.1 + 1) * P.msgLen n ≤ P.r n * P.msgLen n :=
        Nat.mul_le_mul_right _ hi
      omega⟩,
   fun i j ↦ v ⟨P.r n * P.msgLen n + (i.1 * P.chalLen n + j.1), by
      have hi := i.2; have hj := j.2; dsimp only [zkTransBitLen]
      have : i.1 * P.chalLen n + j.1 < (i.1 + 1) * P.chalLen n := by
        rw [Nat.add_mul, one_mul]; omega
      have : (i.1 + 1) * P.chalLen n ≤ P.r n * P.chalLen n :=
        Nat.mul_le_mul_right _ hi
      omega⟩)

private lemma polyBounded_add {f g : ℕ → ℝ} (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded (fun n ↦ f n + g n) := by
  obtain ⟨c₁, hc₁, d₁, h₁⟩ := hf
  obtain ⟨c₂, hc₂, d₂, h₂⟩ := hg
  refine ⟨c₁ + c₂, by linarith, max d₁ d₂, fun n ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp1 : ((n : ℝ) + 1) ^ d₁ ≤ ((n : ℝ) + 1) ^ (max d₁ d₂) :=
    pow_le_pow_right₀ hn1 (le_max_left _ _)
  have hp2 : ((n : ℝ) + 1) ^ d₂ ≤ ((n : ℝ) + 1) ^ (max d₁ d₂) :=
    pow_le_pow_right₀ hn1 (le_max_right _ _)
  calc f n + g n ≤ c₁ * ((n : ℝ) + 1) ^ d₁ + c₂ * ((n : ℝ) + 1) ^ d₂ := add_le_add (h₁ n) (h₂ n)
    _ ≤ c₁ * ((n : ℝ) + 1) ^ (max d₁ d₂) + c₂ * ((n : ℝ) + 1) ^ (max d₁ d₂) :=
        add_le_add (mul_le_mul_of_nonneg_left hp1 hc₁.le)
          (mul_le_mul_of_nonneg_left hp2 hc₂.le)
    _ = (c₁ + c₂) * ((n : ℝ) + 1) ^ (max d₁ d₂) := by ring

private lemma clog_two_le_self (k : ℕ) : Nat.clog 2 k ≤ k := by
  by_cases hk : k = 0
  · subst hk; simp
  · exact (Nat.clog_le_iff_le_pow (by norm_num)).mpr (Nat.lt_pow_self (by norm_num)).le

/-- Round-indexed prefix sampler `S(x; (j, r_S))` for `PublicCoinZKProtocol`, outputting
`(j, packZKTrans (zkMaskPrefix j (Sim(x; r_S))))` when `j < r(n)`. -/
noncomputable def zkSampler {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PublicCoinZKProtocol M L εc εs εzk) : Sampler M where
  mIn := fun n ↦ zkRoundBits P n + P.simRandLen n
  mOut := fun n ↦ zkRoundBits P n + zkTransBitLen P n
  hmIn := by
    simp_rw [Nat.cast_add]
    refine polyBounded_add ?_ P.simRandLen_poly
    obtain ⟨c, hc, d, h⟩ := P.r_poly
    refine ⟨c, hc, d, fun n ↦ ?_⟩
    have hlog : (zkRoundBits P n : ℝ) ≤ P.r n := by
      exact_mod_cast (clog_two_le_self (P.r n))
    exact le_trans hlog (h n)
  hmOut := by
    simp_rw [zkTransBitLen, Nat.cast_add, Nat.cast_mul]
    refine polyBounded_add ?_ (polyBounded_add
      (P.r_poly.mul P.msgLen_poly (fun _ ↦ Nat.cast_nonneg _) (fun _ ↦ Nat.cast_nonneg _))
      (P.r_poly.mul P.chalLen_poly (fun _ ↦ Nat.cast_nonneg _) (fun _ ↦ Nat.cast_nonneg _)))
    obtain ⟨c, hc, d, h⟩ := P.r_poly
    refine ⟨c, hc, d, fun n ↦ ?_⟩
    have hlog : (zkRoundBits P n : ℝ) ≤ P.r n := by
      exact_mod_cast (clog_two_le_self (P.r n))
    exact le_trans hlog (h n)
  eval := fun n x rIn idx ↦
    if h : idx.1 < zkRoundBits P n then rIn ⟨idx.1, by omega⟩
    else
      let jNat : ℕ := ∑ i : Fin (zkRoundBits P n),
        if rIn ⟨i.1, by omega⟩ then 2 ^ i.1 else 0
      if hj : jNat < P.r n then
        let rS : BitString (P.simRandLen n) := fun i ↦ rIn ⟨zkRoundBits P n + i.1, by omega⟩
        let t := zkMaskPrefix jNat (P.sim n x rS)
        let k := idx.1 - zkRoundBits P n
        if hk : k < P.r n * P.msgLen n then
          if hm : 0 < P.msgLen n then
            t.1 ⟨k / P.msgLen n, Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hk)⟩
              ⟨k % P.msgLen n, Nat.mod_lt _ hm⟩
          else false
        else
          if hc : 0 < P.chalLen n then
            let k' := k - P.r n * P.msgLen n
            have hk' : k' < P.r n * P.chalLen n := by
              have := idx.2; dsimp only [zkTransBitLen] at this; omega
            t.2 ⟨k' / P.chalLen n, Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hk')⟩
              ⟨k' % P.chalLen n, Nat.mod_lt _ hc⟩
          else false
      else false
  isUniform := P.sim_prefix_det

/-- Round-indexed extrapolator `N_k(x, z_k)` obtained from an extrapolator `N` for
`zkSampler P`. -/
@[expose] noncomputable def zkNRound {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PublicCoinZKProtocol M L εc εs εzk)
    (N : ∀ n, BitString n → BitString ((zkSampler P).mOut n) →
      FinDist (BitString ((zkSampler P).mIn n)))
    (n : ℕ) (x : BitString n) (k : ℕ)
    (z : ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) :
    FinDist (BitString (P.simRandLen n)) :=
  let jBits := natToBits (zkRoundBits P n) k
  let zBits := packZKTrans P n (zkMaskPrefix k z)
  let outBits : BitString ((zkSampler P).mOut n) := fun idx ↦
    if h : idx.1 < zkRoundBits P n then jBits ⟨idx.1, h⟩
    else zBits ⟨idx.1 - zkRoundBits P n, by
      have := idx.2; dsimp only [zkSampler] at this; omega⟩
  (N n x outBits).bind fun rIn ↦
    FinDist.pure (fun i : Fin (P.simRandLen n) ↦ rIn ⟨zkRoundBits P n + i.1, by
      dsimp only [zkSampler]; omega⟩)

/-- Honest-looking prover `P̃(x, j, z)` (Algorithm 3): samples `r' ← zkNRound P N n x j.1 z`
and outputs the `j`-th prover message `(Sim(x; r')).1 j`. -/
@[expose] noncomputable def zkProverTilde {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PublicCoinZKProtocol M L εc εs εzk)
    (N : ∀ n, BitString n → BitString ((zkSampler P).mOut n) →
      FinDist (BitString ((zkSampler P).mIn n)))
    (n : ℕ) (x : BitString n) (j : Fin (P.r n))
    (z : ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) :
    FinDist (BitString (P.msgLen n)) :=
  (zkNRound P N n x j.1 z).bind fun r' ↦ FinDist.pure ((P.sim n x r').1 j)

/-- Single consistency trial of `N` at round `k` on prefix `z`: samples `r' ← zkNRound`
and checks `zkMaskPrefix k (P.sim n x r') = zkMaskPrefix k z`. -/
@[expose] noncomputable def zkEstIter {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PublicCoinZKProtocol M L εc εs εzk)
    (N : ∀ n, BitString n → BitString ((zkSampler P).mOut n) →
      FinDist (BitString ((zkSampler P).mIn n)))
    (n : ℕ) (x : BitString n) (k : ℕ)
    (z : ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) : FinDist Bool :=
  (zkNRound P N n x k z).bind fun r' ↦
    FinDist.pure (decide (zkMaskPrefix k (P.sim n x r') = zkMaskPrefix k z))

/-- Success probability `q(x, k, z)` of `zkNRound` producing a randomness consistent with
`zkMaskPrefix k z`. -/
noncomputable def zkGoodProb {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PublicCoinZKProtocol M L εc εs εzk)
    (N : ∀ n, BitString n → BitString ((zkSampler P).mOut n) →
      FinDist (BitString ((zkSampler P).mIn n)))
    (n : ℕ) (x : BitString n) (k : ℕ)
    (z : ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) : ℝ :=
  (zkEstIter P N n x k z).prob true

lemma countTrue_le_m {m : ℕ} (v : Fin m → Bool) : countTrue v ≤ m := by
  calc countTrue v ≤ Finset.univ.card := Finset.card_filter_le _ _
    _ = m := Fintype.card_fin m

/-- Empirical consistency estimator `Est(x, k, z)` running `M_est` i.i.d. trials of
`zkEstIter`. -/
@[expose] noncomputable def zkEstimator {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PublicCoinZKProtocol M L εc εs εzk)
    (N : ∀ n, BitString n → BitString ((zkSampler P).mOut n) →
      FinDist (BitString ((zkSampler P).mIn n)))
    (M_est : ℕ → ℕ) (n : ℕ) (x : BitString n) (k : ℕ)
    (z : ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) : FinDist (Fin (M_est n + 1)) :=
  (FinDist.iid (M_est n) (zkEstIter P N n x k z)).bind fun v ↦
    FinDist.pure ⟨countTrue v, Nat.lt_succ_of_le (countTrue_le_m v)⟩

/-- Distinguisher `D(x, tr)` sampling a random round `k` and checking whether `zkEstimator`
falls below `threshNum / threshDen` at round `k`. -/
@[expose] noncomputable def zkDistinguisher {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PublicCoinZKProtocol M L εc εs εzk)
    (N : ∀ n, BitString n → BitString ((zkSampler P).mOut n) →
      FinDist (BitString ((zkSampler P).mIn n)))
    (M_est threshNum threshDen : ℕ → ℕ)
    (n : ℕ) (q : BitString n × ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) : FinDist Bool :=
  (FinDist.uniform (BitString (zkRoundBits P n))).bind fun jBits ↦
    let k := bitsToNat jBits
    if k < P.r n then
      (FinDist.iid (M_est n) (zkEstIter P N n q.1 k q.2)).bind fun v ↦
        FinDist.pure (decide (threshDen n * countTrue v ≤ threshNum n * M_est n))
    else
      FinDist.pure false

/-- Worst-case decider `Alg(x)` (Algorithm 3): runs `⟨zkProverTilde, V⟩(x)` and outputs
`Ver(x, tr)`. -/
@[expose] noncomputable def zkDecider {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PublicCoinZKProtocol M L εc εs εzk)
    (N : ∀ n, BitString n → BitString ((zkSampler P).mOut n) →
      FinDist (BitString ((zkSampler P).mIn n)))
    (n : ℕ) (x : BitString n) : FinDist Bool :=
  (zkRunTranscript (zkProverTilde P N n x)).bind fun tr ↦
    FinDist.pure (P.ver n x tr)

/-! ### PPT Closure for `zkNRound`, `zkProverTilde`, and `zkDecider` -/

lemma zkNRound_isNonUniformPPT {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PublicCoinZKProtocol M L εc εs εzk)
    (N : ∀ n, BitString n → BitString ((zkSampler P).mOut n) →
      FinDist (BitString ((zkSampler P).mIn n)))
    (hN : M.IsNonUniformPPT (fun n (q : BitString n × BitString ((zkSampler P).mOut n)) ↦
      N n q.1 q.2)) :
    M.IsNonUniformPPT (fun n (q : BitString n × Fin (P.r n) ×
        ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) ↦
      zkNRound P N n q.1 q.2.1.1 q.2.2) := by
  have hpack : M.IsUniformDet
      (fun n (q : BitString n × Fin (P.r n) × ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) ↦
        (q.1, fun idx : Fin ((zkSampler P).mOut n) ↦
          if h : idx.1 < zkRoundBits P n then natToBits (zkRoundBits P n) q.2.1.1 ⟨idx.1, h⟩
          else (packZKTrans P n (zkMaskPrefix q.2.1.1 q.2.2))
            ⟨idx.1 - zkRoundBits P n, by
              have := idx.2; dsimp only [zkSampler] at this; omega⟩)) := by
    have hpack2 : M.IsUniformDet
        (fun n (q : BitString n × Fin (P.r n) × ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) ↦
          fun idx : Fin (Nat.clog 2 (P.r n) + (P.r n * P.msgLen n + P.r n * P.chalLen n)) ↦
            if h : idx.1 < Nat.clog 2 (P.r n) then
              decide ((q.2.1.1 / 2 ^ idx.1) % 2 = 1)
            else
              let t := zkMaskPrefix q.2.1.1 q.2.2
              let k := idx.1 - Nat.clog 2 (P.r n)
              if hk : k < P.r n * P.msgLen n then
                if hm : 0 < P.msgLen n then
                  t.1 ⟨k / P.msgLen n, Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hk)⟩
                    ⟨k % P.msgLen n, Nat.mod_lt _ hm⟩
                else false
              else
                if hc : 0 < P.chalLen n then
                  let k' := k - P.r n * P.msgLen n
                  have hk' : k' < P.r n * P.chalLen n := by
                    have := idx.2; omega
                  t.2 ⟨k' / P.chalLen n, Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hk')⟩
                    ⟨k' % P.chalLen n, Nat.mod_lt _ hc⟩
                else false) :=
      M.det_comp M.det_snd P.trans_pack_det
    refine M.det_pair M.det_fst ?_
    dsimp only [zkRoundBits, natToBits, packZKTrans, zkSampler, zkTransBitLen]
    exact hpack2
  have hN' := M.nonuniform_precomp hpack hN
  have hproj : M.IsUniformPPT
      (fun n (p : (BitString n × Fin (P.r n) × ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) ×
          BitString ((zkSampler P).mIn n)) ↦
        FinDist.pure (fun i : Fin (P.simRandLen n) ↦
          p.2 ⟨zkRoundBits P n + i.1, by dsimp only [zkSampler]; omega⟩)) :=
    M.det_to_uniform (M.det_comp M.det_snd P.rS_proj_det)
  exact M.nonuniform_bind hN' (M.uniform_to_nonuniform hproj)

lemma zkProverTilde_isNonUniformPPT {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PublicCoinZKProtocol M L εc εs εzk)
    (N : ∀ n, BitString n → BitString ((zkSampler P).mOut n) →
      FinDist (BitString ((zkSampler P).mIn n)))
    (hN : M.IsNonUniformPPT (fun n (q : BitString n × BitString ((zkSampler P).mOut n)) ↦
      N n q.1 q.2)) :
    M.IsNonUniformPPT (fun n (q : BitString n × Fin (P.r n) ×
        ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) ↦
      zkProverTilde P N n q.1 q.2.1 q.2.2) := by
  have hNround := zkNRound_isNonUniformPPT P N hN
  have hsim : M.IsUniformDet
      (fun n (p : (BitString n × Fin (P.r n) × ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) ×
          BitString (P.simRandLen n)) ↦ (P.sim n p.1.1 p.2).1 p.1.2.1) := by
    have hs : M.IsUniformDet
        (fun n (p : (BitString n × Fin (P.r n) × ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) ×
            BitString (P.simRandLen n)) ↦ P.sim n p.1.1 p.2) :=
      M.det_comp (M.det_pair (M.det_comp M.det_fst M.det_fst) M.det_snd) P.sim_det
    have h1 : M.IsUniformDet
        (fun n (p : (BitString n × Fin (P.r n) × ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) ×
            BitString (P.simRandLen n)) ↦ (P.sim n p.1.1 p.2).1) :=
      M.det_comp hs M.det_fst
    have hj : M.IsUniformDet
        (fun n (p : (BitString n × Fin (P.r n) × ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) ×
            BitString (P.simRandLen n)) ↦ p.1.2.1) :=
      M.det_comp (M.det_comp M.det_fst M.det_snd) M.det_fst
    exact M.det_comp (M.det_pair h1 hj)
      (M.det_fin_get (k := P.r) (β := fun n ↦ BitString (P.msgLen n)) P.r_poly)
  exact M.nonuniform_bind hNround (M.uniform_to_nonuniform (M.det_to_uniform hsim))

private lemma finDist_bind_pure {α : Type} [Fintype α] [DecidableEq α] (μ : FinDist α) :
    μ.bind FinDist.pure = μ := by
  cases μ with
  | mk prob nonneg sum_eq_one =>
    simp only [FinDist.bind, FinDist.pure, FinDist.mk.injEq]
    funext x
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hne; simp [hne.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))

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
  | zero =>
    rw [Fin.foldl_zero, FinDist.pure_bind]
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
      simp only [show m < r by omega, ↓reduceDIte]
      rw [FinDist.bind_assoc]
      congr 1; funext a
      rw [FinDist.bind_assoc]
      congr 1; funext c
      rw [FinDist.pure_bind]
    simp only [Fin.val_last]
    simp_rw [hstep]
    exact ih (Nat.le_of_lt hm)

private lemma zkRunFrom_eq_foldl {r msgLen chalLen : ℕ}
    (nextMsg : Fin r → ZKTrans r msgLen chalLen → FinDist (BitString msgLen))
    (t : ZKTrans r msgLen chalLen) :
    zkRunFrom nextMsg 0 t =
      Fin.foldl r
        (fun acc (j : Fin r) ↦
          acc.bind fun tr ↦ (nextMsg j tr).bind fun a ↦
            (FinDist.uniform (BitString chalLen)).bind fun c ↦
              FinDist.pure (Function.update tr.1 j a, Function.update tr.2 j c))
        (FinDist.pure t) := by
  have h := (zkRunFrom_bind_foldl nextMsg r le_rfl t).symm
  have hend : zkRunFrom nextMsg r = FinDist.pure := by
    funext tr; unfold zkRunFrom; simp only [lt_self_iff_false, ↓reduceDIte]
  rw [hend, finDist_bind_pure] at h
  exact h

lemma zkDecider_isNonUniformPPT {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PublicCoinZKProtocol M L εc εs εzk)
    (N : ∀ n, BitString n → BitString ((zkSampler P).mOut n) →
      FinDist (BitString ((zkSampler P).mIn n)))
    (hN : M.IsNonUniformPPT (fun n (q : BitString n × BitString ((zkSampler P).mOut n)) ↦
      N n q.1 q.2)) :
    M.IsNonUniformPPT (zkDecider P N) := by
  have hPtilde := zkProverTilde_isNonUniformPPT P N hN
  let step : ∀ n, BitString n → Fin (P.r n) →
      ZKTrans (P.r n) (P.msgLen n) (P.chalLen n) →
      FinDist (ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) :=
    fun n x j tr ↦ (zkProverTilde P N n x j tr).bind fun a ↦
      (FinDist.uniform (BitString (P.chalLen n))).bind fun c ↦
        FinDist.pure (Function.update tr.1 j a, Function.update tr.2 j c)
  have hstep : M.IsNonUniformPPT (fun n (p : BitString n × Fin (P.r n) ×
      ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) ↦ step n p.1 p.2.1 p.2.2) := by
    have hchal : M.IsUniformPPT
        (fun n (_ : (BitString n × Fin (P.r n) ×
          ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) × BitString (P.msgLen n)) ↦
          FinDist.uniform (BitString (P.chalLen n))) :=
      M.uniform_unif P.chalLen P.chalLen_poly
    have hupd : M.IsUniformDet
        (fun n (p : ((BitString n × Fin (P.r n) ×
            ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) × BitString (P.msgLen n)) ×
            BitString (P.chalLen n)) ↦
          (Function.update p.1.1.2.2.1 p.1.1.2.1 p.1.2,
           Function.update p.1.1.2.2.2 p.1.1.2.1 p.2)) := by
      have htr : M.IsUniformDet (fun n (p : ((BitString n × Fin (P.r n) ×
          ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) × BitString (P.msgLen n)) ×
          BitString (P.chalLen n)) ↦ p.1.1.2.2) :=
        M.det_comp (M.det_comp (M.det_comp M.det_fst M.det_fst) M.det_snd) M.det_snd
      have ht1 : M.IsUniformDet (fun n (p : ((BitString n × Fin (P.r n) ×
          ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) × BitString (P.msgLen n)) ×
          BitString (P.chalLen n)) ↦ p.1.1.2.2.1) :=
        M.det_comp htr M.det_fst
      have ht2 : M.IsUniformDet (fun n (p : ((BitString n × Fin (P.r n) ×
          ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) × BitString (P.msgLen n)) ×
          BitString (P.chalLen n)) ↦ p.1.1.2.2.2) :=
        M.det_comp htr M.det_snd
      have hj : M.IsUniformDet (fun n (p : ((BitString n × Fin (P.r n) ×
          ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) × BitString (P.msgLen n)) ×
          BitString (P.chalLen n)) ↦ p.1.1.2.1) :=
        M.det_comp (M.det_comp (M.det_comp M.det_fst M.det_fst) M.det_snd) M.det_fst
      have ha : M.IsUniformDet (fun n (p : ((BitString n × Fin (P.r n) ×
          ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) × BitString (P.msgLen n)) ×
          BitString (P.chalLen n)) ↦ p.1.2) :=
        M.det_comp M.det_fst M.det_snd
      have hc : M.IsUniformDet (fun n (p : ((BitString n × Fin (P.r n) ×
          ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) × BitString (P.msgLen n)) ×
          BitString (P.chalLen n)) ↦ p.2) := M.det_snd
      exact M.det_pair
        (M.det_comp (M.det_pair ht1 (M.det_pair hj ha)) (M.det_fin_update P.r_poly))
        (M.det_comp (M.det_pair ht2 (M.det_pair hj hc)) (M.det_fin_update P.r_poly))
    have hupd_unif : M.IsUniformPPT
        (fun n (p : ((BitString n × Fin (P.r n) × ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) ×
            BitString (P.msgLen n)) × BitString (P.chalLen n)) ↦
          FinDist.pure (Function.update p.1.1.2.2.1 p.1.1.2.1 p.1.2,
            Function.update p.1.1.2.2.2 p.1.1.2.1 p.2)) :=
      M.det_to_uniform hupd
    have hinner : M.IsNonUniformPPT
        (fun n (p : (BitString n × Fin (P.r n) × ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) ×
            BitString (P.msgLen n)) ↦
          (FinDist.uniform (BitString (P.chalLen n))).bind fun c ↦
            FinDist.pure (Function.update p.1.2.2.1 p.1.2.1 p.2,
              Function.update p.1.2.2.2 p.1.2.1 c)) :=
      M.nonuniform_bind (M.uniform_to_nonuniform hchal)
        (M.uniform_to_nonuniform hupd_unif)
    exact M.nonuniform_bind hPtilde hinner
  have hinit : M.IsUniformDet
      (fun n (_ : BitString n) ↦
        ((fun _ _ ↦ false, fun _ _ ↦ false) : ZKTrans (P.r n) (P.msgLen n) (P.chalLen n))) :=
    M.det_pair (M.det_const_false_vec P.r P.msgLen P.r_poly P.msgLen_poly)
      (M.det_const_false_vec P.r P.chalLen P.r_poly P.chalLen_poly)
  have hrun : M.IsNonUniformPPT (fun n x ↦ zkRunTranscript (zkProverTilde P N n x)) :=
    M.nonuniform_iter P.r P.r_poly step _ (fun n x ↦ zkRunTranscript (zkProverTilde P N n x))
      hstep hinit (fun n x ↦ zkRunFrom_eq_foldl _ _)
  exact M.nonuniform_bind hrun (M.uniform_to_nonuniform (M.det_to_uniform P.ver_det))

/-! ### Round-Wise Extrapolation Distance & Distinguisher Bounds -/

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
    -- Actually `2 ^ (clog 2 m - 1) < m`, so `2 ^ clog 2 m = 2 * 2 ^ (clog 2 m - 1) < 2 * m`!
    have hpred : 2 ^ (Nat.clog 2 m - 1) < m := by
      by_contra hge
      push Not at hge
      have := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hge
      omega
    calc 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
      _ < 2 * m := Nat.mul_lt_mul_of_pos_left hpred (by norm_num)

/-- Real round-`k` pair `(r_S, zkMaskPrefix k (Sim(x; r_S)))`. -/
@[expose] noncomputable def zkRoundRealPair {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PublicCoinZKProtocol M L εc εs εzk) (n : ℕ) (x : BitString n) (k : ℕ) :
    FinDist (BitString (P.simRandLen n) × ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) :=
  (FinDist.uniform (BitString (P.simRandLen n))).bind fun rS ↦
    FinDist.pure (rS, zkMaskPrefix k (P.sim n x rS))

/-- Extrapolated round-`k` pair `(r', z_k)` where `r' ← zkNRound P N n x k z_k`. -/
@[expose] noncomputable def zkRoundExtrapPair {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PublicCoinZKProtocol M L εc εs εzk)
    (N : ∀ n, BitString n → BitString ((zkSampler P).mOut n) →
      FinDist (BitString ((zkSampler P).mIn n)))
    (n : ℕ) (x : BitString n) (k : ℕ) :
    FinDist (BitString (P.simRandLen n) × ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) :=
  (FinDist.uniform (BitString (P.simRandLen n))).bind fun rS ↦
    let z := zkMaskPrefix k (P.sim n x rS)
    (zkNRound P N n x k z).bind fun r' ↦ FinDist.pure (r', z)

private lemma unpackZKTrans_packZKTrans {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PublicCoinZKProtocol M L εc εs εzk) (n : ℕ)
    (t : ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) :
    unpackZKTrans P n (packZKTrans P n t) = t := by
  ext i j
  · simp only [unpackZKTrans, packZKTrans]
    have hj : 0 < P.msgLen n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
    have hlt : i.1 * P.msgLen n + j.1 < P.r n * P.msgLen n := by
      have hi : i.1 + 1 ≤ P.r n := i.2
      calc i.1 * P.msgLen n + j.1 < i.1 * P.msgLen n + P.msgLen n := Nat.add_lt_add_left j.2 _
        _ = (i.1 + 1) * P.msgLen n := by ring
        _ ≤ P.r n * P.msgLen n := Nat.mul_le_mul_right _ hi
    simp only [hlt, hj, ↓reduceDIte]
    have hdiv : (i.1 * P.msgLen n + j.1) / P.msgLen n = i.1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hj, Nat.div_eq_of_lt j.2, zero_add]
    have hmod : (i.1 * P.msgLen n + j.1) % P.msgLen n = j.1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
    exact congrArg₂ t.1 (Fin.ext hdiv) (Fin.ext hmod)
  · simp only [unpackZKTrans, packZKTrans]
    have hj : 0 < P.chalLen n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
    have hnot : ¬ (P.r n * P.msgLen n + (i.1 * P.chalLen n + j.1) < P.r n * P.msgLen n) := by
      omega
    simp only [hnot, hj, ↓reduceDIte]
    have hsub : P.r n * P.msgLen n + (i.1 * P.chalLen n + j.1) - P.r n * P.msgLen n =
        i.1 * P.chalLen n + j.1 := by omega
    have hdiv : (i.1 * P.chalLen n + j.1) / P.chalLen n = i.1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hj, Nat.div_eq_of_lt j.2, zero_add]
    have hmod : (i.1 * P.chalLen n + j.1) % P.chalLen n = j.1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
    simp_rw [hsub]
    exact congrArg₂ t.2 (Fin.ext hdiv) (Fin.ext hmod)

private def bitStringAddEquiv (a b : ℕ) :
    BitString (a + b) ≃ BitString a × BitString b where
  toFun v := (fun i ↦ v ⟨i.1, by omega⟩, fun j ↦ v ⟨a + j.1, by omega⟩)
  invFun p i := if h : i.1 < a then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - a, by omega⟩
  left_inv v := by
    funext i
    by_cases h : i.1 < a
    · simp [h]
    · simp only [h, ↓reduceDIte]
      have hidx : (⟨a + (i.1 - a), by omega⟩ : Fin (a + b)) = i := Fin.ext (by dsimp only; omega)
      rw [hidx]
  right_inv p := by
    ext i
    · simp [i.2]
    · have hnot : ¬ (a + i.1 < a) := by omega
      simp only [hnot, ↓reduceDIte]
      have hidx : (⟨a + i.1 - a, by omega⟩ : Fin b) = i := Fin.ext (by dsimp only; omega)
      rw [hidx]

@[simp] private lemma bitStringAddEquiv_symm_lt {a b : ℕ} (p : BitString a × BitString b)
    (i : Fin (a + b)) (h : i.1 < a) :
    (bitStringAddEquiv a b).symm p i = p.1 ⟨i.1, h⟩ := by
  simp [bitStringAddEquiv, h]

@[simp] private lemma bitStringAddEquiv_symm_add {a b : ℕ} (p : BitString a × BitString b)
    (j : Fin b) :
    (bitStringAddEquiv a b).symm p ⟨a + j.1, by omega⟩ = p.2 j := by
  have hnot : ¬ (a + j.1 < a) := by omega
  simp only [bitStringAddEquiv, Equiv.coe_fn_symm_mk, hnot, ↓reduceDIte]
  exact congrArg p.2 (Fin.ext (by dsimp only; omega))

private lemma zkSampler_eval_lt {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PublicCoinZKProtocol M L εc εs εzk) {n : ℕ} (x : BitString n)
    (jBits : BitString (zkRoundBits P n)) (rS : BitString (P.simRandLen n)) :
    (fun i : Fin (zkRoundBits P n) ↦
      (zkSampler P).eval n x
        ((bitStringAddEquiv (zkRoundBits P n) (P.simRandLen n)).symm (jBits, rS))
        ⟨i.1, by dsimp only [zkSampler]; omega⟩) = jBits := by
  funext i
  simp only [zkSampler, i.2, ↓reduceDIte]
  exact bitStringAddEquiv_symm_lt (jBits, rS) ⟨i.1, by omega⟩ i.2

private lemma zkSampler_eval_add {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PublicCoinZKProtocol M L εc εs εzk) {n : ℕ} (x : BitString n)
    {k : ℕ} (hk : k < P.r n) (hkb : k < 2 ^ zkRoundBits P n)
    (rS : BitString (P.simRandLen n)) :
    (fun i : Fin (zkTransBitLen P n) ↦
      (zkSampler P).eval n x
        ((bitStringAddEquiv (zkRoundBits P n) (P.simRandLen n)).symm
          (natToBits (zkRoundBits P n) k, rS))
        ⟨zkRoundBits P n + i.1, by dsimp only [zkSampler]; omega⟩) =
      packZKTrans P n (zkMaskPrefix k (P.sim n x rS)) := by
  funext i
  dsimp only [zkSampler]
  have hnot : ¬ (zkRoundBits P n + i.1 < zkRoundBits P n) := by omega
  have hjNat : bitsToNat (fun j : Fin (zkRoundBits P n) ↦
      (bitStringAddEquiv (zkRoundBits P n) (P.simRandLen n)).symm
        (natToBits (zkRoundBits P n) k, rS) ⟨j.1, by omega⟩) = k := by
    have hfun : (fun j : Fin (zkRoundBits P n) ↦
        (bitStringAddEquiv (zkRoundBits P n) (P.simRandLen n)).symm
          (natToBits (zkRoundBits P n) k, rS) ⟨j.1, by omega⟩) =
        natToBits (zkRoundBits P n) k := by
      funext j
      exact bitStringAddEquiv_symm_lt (natToBits (zkRoundBits P n) k, rS)
        ⟨j.1, by omega⟩ j.2
    rw [hfun, bitsToNat_natToBits hkb]
  have hbits : (∑ j : Fin (zkRoundBits P n),
      if (bitStringAddEquiv (zkRoundBits P n) (P.simRandLen n)).symm
        (natToBits (zkRoundBits P n) k, rS) ⟨j.1, by omega⟩ = true
      then 2 ^ j.1 else 0) = k := hjNat
  simp only [hnot, ↓reduceDIte, hbits, hk]
  have hsub : zkRoundBits P n + i.1 - zkRoundBits P n = i.1 := by omega
  have hrS_eq : (fun j : Fin (P.simRandLen n) ↦
      (bitStringAddEquiv (zkRoundBits P n) (P.simRandLen n)).symm
        (natToBits (zkRoundBits P n) k, rS) ⟨zkRoundBits P n + j.1, by omega⟩) = rS := by
    funext j; exact bitStringAddEquiv_symm_add _ j
  simp only [hsub, hrS_eq, packZKTrans, zkTransBitLen]

private noncomputable def zkSamplerEquiv {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PublicCoinZKProtocol M L εc εs εzk) (n : ℕ) :
    BitString ((zkSampler P).mIn n) ≃ BitString (zkRoundBits P n) × BitString (P.simRandLen n) :=
  bitStringAddEquiv (zkRoundBits P n) (P.simRandLen n)

/-- Round-`k` statistical distance bound from `zkSampler` `io-UE` error `δ`. -/
lemma statDist_round_le {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PublicCoinZKProtocol M L εc εs εzk)
    (N : ∀ n, BitString n → BitString ((zkSampler P).mOut n) →
      FinDist (BitString ((zkSampler P).mIn n)))
    (n : ℕ) (x : BitString n) {δ : ℝ}
    (hδ : statDist (samplerRealPair (zkSampler P) n x)
      (samplerExtrapPair (zkSampler P) N n x) ≤ δ)
    (k : ℕ) (hk : k < P.r n) :
    statDist (zkRoundRealPair P n x k) (zkRoundExtrapPair P N n x k) ≤
      2 * (P.r n : ℝ) * δ := by
  have hk_lt_pow : k < 2 ^ zkRoundBits P n :=
    lt_of_lt_of_le hk (Nat.le_pow_clog (by norm_num) (P.r n))
  let _ : DecidableEq (Option (BitString (P.simRandLen n) ×
      ZKTrans (P.r n) (P.msgLen n) (P.chalLen n))) := Classical.decEq _
  let post : BitString ((zkSampler P).mIn n) × BitString ((zkSampler P).mOut n) →
      FinDist (Option (BitString (P.simRandLen n) ×
        ZKTrans (P.r n) (P.msgLen n) (P.chalLen n))) :=
    fun p ↦
      let jBits : BitString (zkRoundBits P n) := fun i ↦
        p.2 ⟨i.1, by dsimp only [zkSampler]; omega⟩
      if jBits = natToBits (zkRoundBits P n) k then
        let rS : BitString (P.simRandLen n) := fun i ↦
          p.1 ⟨zkRoundBits P n + i.1, by dsimp only [zkSampler]; omega⟩
        let zBits : BitString (zkTransBitLen P n) := fun i ↦
          p.2 ⟨zkRoundBits P n + i.1, by dsimp only [zkSampler]; omega⟩
        FinDist.pure (some (rS, unpackZKTrans P n zBits))
      else FinDist.pure none
  have hsd := le_trans (statDist_bind_le _ _ post) hδ
  have hpow_lt := pow_clog_two_lt_two_mul (P.r_pos n)
  have hcard_in : (Fintype.card (BitString ((zkSampler P).mIn n)) : ℝ) =
      (2 ^ zkRoundBits P n : ℝ) * (Fintype.card (BitString (P.simRandLen n)) : ℝ) := by
    simp [zkSampler, pow_add]
  have hreal_some : ∀ p : BitString (P.simRandLen n) ×
      ZKTrans (P.r n) (P.msgLen n) (P.chalLen n),
      ((samplerRealPair (zkSampler P) n x).bind post).prob (some p) =
        (1 / (2 ^ zkRoundBits P n : ℝ)) * (zkRoundRealPair P n x k).prob p := by
    intro p
    dsimp only [samplerRealPair, zkRoundRealPair]
    rw [FinDist.bind_assoc]
    simp_rw [FinDist.pure_bind]
    simp only [FinDist.bind, FinDist.pure]
    have hsum_add :
        (∑ x_1 : BitString ((zkSampler P).mIn n),
          (FinDist.uniform (BitString ((zkSampler P).mIn n))).prob x_1 *
            (post (x_1, (zkSampler P).eval n x x_1)).prob (some p)) =
          ∑ q : BitString (zkRoundBits P n) × BitString (P.simRandLen n),
            (FinDist.uniform (BitString ((zkSampler P).mIn n))).prob
              ((zkSamplerEquiv P n).symm q) *
              (post ((zkSamplerEquiv P n).symm q,
                (zkSampler P).eval n x ((zkSamplerEquiv P n).symm q))).prob (some p) :=
      ((zkSamplerEquiv P n).symm.sum_comp _).symm
    rw [hsum_add, Fintype.sum_prod_type]
    have hsplit_j : ∀ jBits : BitString (zkRoundBits P n),
        (∑ rS : BitString (P.simRandLen n),
          (FinDist.uniform (BitString ((zkSampler P).mIn n))).prob
            ((zkSamplerEquiv P n).symm (jBits, rS)) *
          (post ((zkSamplerEquiv P n).symm (jBits, rS),
            (zkSampler P).eval n x ((zkSamplerEquiv P n).symm (jBits, rS)))).prob (some p)) =
          if jBits = natToBits (zkRoundBits P n) k then
            (1 / (2 ^ zkRoundBits P n : ℝ)) * ∑ rS : BitString (P.simRandLen n),
              (FinDist.uniform (BitString (P.simRandLen n))).prob rS *
              (if (rS, zkMaskPrefix k (P.sim n x rS)) = p then (1 : ℝ) else 0)
          else 0 := by
      intro jBits
      by_cases hj : jBits = natToBits (zkRoundBits P n) k
      · subst hj
        simp only [↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun rS _ ↦ ?_
        have h_unif :
            (FinDist.uniform (BitString ((zkSampler P).mIn n))).prob
              ((zkSamplerEquiv P n).symm (natToBits (zkRoundBits P n) k, rS)) =
              (1 / (2 ^ zkRoundBits P n : ℝ)) *
                (FinDist.uniform (BitString (P.simRandLen n))).prob rS := by
          simp only [FinDist.uniform, hcard_in]
          field_simp
        have hj_eval := zkSampler_eval_lt P x (natToBits (zkRoundBits P n) k) rS
        have hz_eval := zkSampler_eval_add P x hk hk_lt_pow rS
        have hrS_proj : (fun i : Fin (P.simRandLen n) ↦
            ((zkSamplerEquiv P n).symm (natToBits (zkRoundBits P n) k, rS))
              ⟨zkRoundBits P n + i.1, by dsimp only [zkSampler]; omega⟩) = rS := by
          funext i
          exact bitStringAddEquiv_symm_add (natToBits (zkRoundBits P n) k, rS) i
        dsimp only [post]
        change (FinDist.uniform (BitString ((zkSampler P).mIn n))).prob
            ((zkSamplerEquiv P n).symm (natToBits (zkRoundBits P n) k, rS)) *
          (if (fun i ↦ (zkSampler P).eval n x ((bitStringAddEquiv (zkRoundBits P n)
              (P.simRandLen n)).symm (natToBits (zkRoundBits P n) k, rS))
              ⟨i.1, by dsimp only [zkSampler]; omega⟩) = natToBits (zkRoundBits P n) k
          then FinDist.pure (some (fun i ↦ ((zkSamplerEquiv P n).symm
              (natToBits (zkRoundBits P n) k, rS)) ⟨zkRoundBits P n + i.1, by
                dsimp only [zkSampler]; omega⟩,
            unpackZKTrans P n (fun i ↦ (zkSampler P).eval n x
              ((bitStringAddEquiv (zkRoundBits P n) (P.simRandLen n)).symm
                (natToBits (zkRoundBits P n) k, rS))
              ⟨zkRoundBits P n + i.1, by dsimp only [zkSampler]; omega⟩)))
          else FinDist.pure none).prob (some p) = _
        rw [hj_eval, hz_eval, unpackZKTrans_packZKTrans, hrS_proj, h_unif, mul_assoc]
        simp only [↓reduceIte, FinDist.pure, Option.some.injEq, eq_comm]
      · simp only [hj, ↓reduceIte]
        refine Finset.sum_eq_zero fun rS _ ↦ ?_
        have hj_eval := zkSampler_eval_lt P x jBits rS
        dsimp only [post]
        change _ * (if (fun i ↦ (zkSampler P).eval n x
            ((bitStringAddEquiv (zkRoundBits P n) (P.simRandLen n)).symm (jBits, rS))
            ⟨i.1, by dsimp only [zkSampler]; omega⟩) = natToBits (zkRoundBits P n) k
          then _ else FinDist.pure none).prob (some p) = 0
        rw [hj_eval]
        simp [hj, FinDist.pure]
    rw [Finset.sum_congr rfl fun jBits _ ↦ hsplit_j jBits]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine congrArg ((1 / (2 ^ zkRoundBits P n : ℝ)) * ·) ?_
    refine Finset.sum_congr rfl fun rS _ ↦ ?_
    by_cases heq : (rS, zkMaskPrefix k (P.sim n x rS)) = p
    · subst heq; simp
    · have hne : p ≠ (rS, zkMaskPrefix k (P.sim n x rS)) := fun h ↦ heq h.symm
      simp [heq, hne]
  have hextrap_some : ∀ p : BitString (P.simRandLen n) ×
      ZKTrans (P.r n) (P.msgLen n) (P.chalLen n),
      ((samplerExtrapPair (zkSampler P) N n x).bind post).prob (some p) =
        (1 / (2 ^ zkRoundBits P n : ℝ)) * (zkRoundExtrapPair P N n x k).prob p := by
    intro p
    dsimp only [samplerExtrapPair, zkRoundExtrapPair]
    rw [FinDist.bind_assoc]
    simp_rw [FinDist.bind_assoc, FinDist.pure_bind]
    simp only [FinDist.bind]
    have hsum_add :
        (∑ x_1 : BitString ((zkSampler P).mIn n),
          (FinDist.uniform (BitString ((zkSampler P).mIn n))).prob x_1 *
            ∑ x_2 : BitString ((zkSampler P).mIn n),
              (N n x ((zkSampler P).eval n x x_1)).prob x_2 *
                (post (x_2, (zkSampler P).eval n x x_1)).prob (some p)) =
          ∑ q : BitString (zkRoundBits P n) × BitString (P.simRandLen n),
            (FinDist.uniform (BitString ((zkSampler P).mIn n))).prob
              ((zkSamplerEquiv P n).symm q) *
              ∑ x_2 : BitString ((zkSampler P).mIn n),
                (N n x ((zkSampler P).eval n x ((zkSamplerEquiv P n).symm q))).prob x_2 *
                  (post (x_2, (zkSampler P).eval n x
                    ((zkSamplerEquiv P n).symm q))).prob (some p) :=
      ((zkSamplerEquiv P n).symm.sum_comp _).symm
    rw [hsum_add, Fintype.sum_prod_type]
    have hsplit_j : ∀ jBits : BitString (zkRoundBits P n),
        (∑ rS : BitString (P.simRandLen n),
          (FinDist.uniform (BitString ((zkSampler P).mIn n))).prob
            ((zkSamplerEquiv P n).symm (jBits, rS)) *
          ((N n x ((zkSampler P).eval n x ((zkSamplerEquiv P n).symm (jBits, rS)))).bind
            fun r' ↦ post (r', (zkSampler P).eval n x
              ((zkSamplerEquiv P n).symm (jBits, rS)))).prob (some p)) =
          if jBits = natToBits (zkRoundBits P n) k then
            (1 / (2 ^ zkRoundBits P n : ℝ)) * ∑ rS : BitString (P.simRandLen n),
              (FinDist.uniform (BitString (P.simRandLen n))).prob rS *
              ((zkNRound P N n x k (zkMaskPrefix k (P.sim n x rS))).bind fun r' ↦
                FinDist.pure (r', zkMaskPrefix k (P.sim n x rS))).prob p
          else 0 := by
      intro jBits
      by_cases hj : jBits = natToBits (zkRoundBits P n) k
      · subst hj
        simp only [↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun rS _ ↦ ?_
        have h_unif :
            (FinDist.uniform (BitString ((zkSampler P).mIn n))).prob
              ((zkSamplerEquiv P n).symm (natToBits (zkRoundBits P n) k, rS)) =
              (1 / (2 ^ zkRoundBits P n : ℝ)) *
                (FinDist.uniform (BitString (P.simRandLen n))).prob rS := by
          simp only [FinDist.uniform, hcard_in]
          field_simp
        have hj_eval := zkSampler_eval_lt P x (natToBits (zkRoundBits P n) k) rS
        have hz_eval := zkSampler_eval_add P x hk hk_lt_pow rS
        have heval_eq : (zkSampler P).eval n x
            ((zkSamplerEquiv P n).symm (natToBits (zkRoundBits P n) k, rS)) =
            (fun idx : Fin ((zkSampler P).mOut n) ↦
              if h : idx.1 < zkRoundBits P n then natToBits (zkRoundBits P n) k ⟨idx.1, h⟩
              else packZKTrans P n (zkMaskPrefix k (zkMaskPrefix k (P.sim n x rS)))
                ⟨idx.1 - zkRoundBits P n, by
                  have hidx2 := idx.2
                  change idx.1 < zkRoundBits P n + zkTransBitLen P n at hidx2
                  omega⟩) := by
          funext idx
          by_cases hidx : idx.1 < zkRoundBits P n
          · have := congrFun hj_eval ⟨idx.1, hidx⟩
            simp only [zkSamplerEquiv, hidx, ↓reduceDIte]
            exact (congrArg ((zkSampler P).eval n x _) (Fin.ext rfl)).trans this
          · have hlt : idx.1 - zkRoundBits P n < zkTransBitLen P n := by
              have hidx2 := idx.2
              change idx.1 < zkRoundBits P n + zkTransBitLen P n at hidx2
              omega
            have := congrFun hz_eval ⟨idx.1 - zkRoundBits P n, hlt⟩
            have hmask : zkMaskPrefix k (zkMaskPrefix k (P.sim n x rS)) =
                zkMaskPrefix k (P.sim n x rS) := by
              ext u v <;> by_cases hu : u.1 < k <;> simp [zkMaskPrefix, hu]
            rw [hmask]
            simp only [zkSamplerEquiv, hidx, ↓reduceDIte]
            exact (congrArg ((zkSampler P).eval n x _)
              (Fin.ext (by dsimp only; omega))).trans this
        rw [h_unif, mul_assoc]
        congr 1
        simp only [zkNRound, FinDist.bind, FinDist.pure, post, heval_eq]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun rIn _ ↦ ?_
        have hz_in : (fun i : Fin (zkTransBitLen P n) ↦
            if h : zkRoundBits P n + i.1 < zkRoundBits P n then
              natToBits (zkRoundBits P n) k ⟨zkRoundBits P n + i.1, h⟩
            else packZKTrans P n (zkMaskPrefix k (zkMaskPrefix k (P.sim n x rS)))
              ⟨zkRoundBits P n + i.1 - zkRoundBits P n, by omega⟩) =
            packZKTrans P n (zkMaskPrefix k (P.sim n x rS)) := by
          funext i
          have hnot : ¬ (zkRoundBits P n + i.1 < zkRoundBits P n) := by omega
          have hsub : zkRoundBits P n + i.1 - zkRoundBits P n = i.1 := by omega
          have hmask : zkMaskPrefix k (zkMaskPrefix k (P.sim n x rS)) =
              zkMaskPrefix k (P.sim n x rS) := by
            ext u v <;> by_cases hu : u.1 < k <;> simp [zkMaskPrefix, hu]
          simp [hnot, hsub, hmask]
        simp only [hz_in, unpackZKTrans_packZKTrans]
        rw [Finset.sum_eq_single (fun i : Fin (P.simRandLen n) ↦
            rIn ⟨zkRoundBits P n + i.1, by dsimp only [zkSampler]; omega⟩)]
        · by_cases heq : ((fun i : Fin (P.simRandLen n) ↦
              rIn ⟨zkRoundBits P n + i.1, by dsimp only [zkSampler]; omega⟩),
              zkMaskPrefix k (P.sim n x rS)) = p <;> simp [heq]
        · intro r' _ hne
          have hne' : r' ≠ fun i ↦ rIn ⟨zkRoundBits P n + i.1, by
              dsimp only [zkSampler]; omega⟩ := hne
          simp [hne']
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · simp only [hj, ↓reduceIte]
        refine Finset.sum_eq_zero fun rS _ ↦ ?_
        have hj_eval := zkSampler_eval_lt P x jBits rS
        have hzero : ((N n x ((zkSampler P).eval n x
              ((zkSamplerEquiv P n).symm (jBits, rS)))).bind
            fun r' ↦ post (r', (zkSampler P).eval n x
              ((zkSamplerEquiv P n).symm (jBits, rS)))).prob (some p) = 0 := by
          simp only [FinDist.bind]
          refine Finset.sum_eq_zero fun r' _ ↦ ?_
          dsimp only [post]
          change _ * (if (fun i ↦ (zkSampler P).eval n x
              ((bitStringAddEquiv (zkRoundBits P n) (P.simRandLen n)).symm (jBits, rS))
              ⟨i.1, by dsimp only [zkSampler]; omega⟩) = natToBits (zkRoundBits P n) k
            then _ else FinDist.pure none).prob (some p) = 0
          rw [hj_eval]
          simp [hj, FinDist.pure]
        rw [hzero, mul_zero]
    simp only [FinDist.bind] at hsplit_j ⊢
    rw [Finset.sum_congr rfl fun jBits _ ↦ hsplit_j jBits]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsum_some :
      (1 / (2 ^ zkRoundBits P n : ℝ)) *
          statDist (zkRoundRealPair P n x k) (zkRoundExtrapPair P N n x k) ≤
        statDist ((samplerRealPair (zkSampler P) n x).bind post)
          ((samplerExtrapPair (zkSampler P) N n x).bind post) := by
    unfold statDist
    have hsplit_opt : ∀ f : Option (BitString (P.simRandLen n) ×
        ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) → ℝ, (∀ x, 0 ≤ f x) →
        ∑ p : BitString (P.simRandLen n) × ZKTrans (P.r n) (P.msgLen n) (P.chalLen n),
          f (some p) ≤ ∑ o, f o := by
      intro f hf
      rw [Fintype.sum_option]
      linarith [hf none]
    have h1 := hsplit_opt (fun o ↦ |((samplerRealPair (zkSampler P) n x).bind post).prob o -
      ((samplerExtrapPair (zkSampler P) N n x).bind post).prob o|) (fun _ ↦ abs_nonneg _)
    have h2 : ∑ p : BitString (P.simRandLen n) × ZKTrans (P.r n) (P.msgLen n) (P.chalLen n),
        |((samplerRealPair (zkSampler P) n x).bind post).prob (some p) -
          ((samplerExtrapPair (zkSampler P) N n x).bind post).prob (some p)| =
        (1 / (2 ^ zkRoundBits P n : ℝ)) *
          ∑ p, |(zkRoundRealPair P n x k).prob p - (zkRoundExtrapPair P N n x k).prob p| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [hreal_some p, hextrap_some p, ← mul_sub, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 ^ zkRoundBits P n : ℝ))]
    linarith
  have h2pow_pos : (0 : ℝ) < 2 ^ zkRoundBits P n := by positivity
  have h2r_le : (2 ^ zkRoundBits P n : ℝ) ≤ 2 * (P.r n : ℝ) := by exact_mod_cast hpow_lt.le
  calc statDist (zkRoundRealPair P n x k) (zkRoundExtrapPair P N n x k)
      = (2 ^ zkRoundBits P n : ℝ) * ((1 / (2 ^ zkRoundBits P n : ℝ)) *
          statDist (zkRoundRealPair P n x k) (zkRoundExtrapPair P N n x k)) := by
        field_simp [h2pow_pos.ne']
    _ ≤ (2 ^ zkRoundBits P n : ℝ) * δ :=
        mul_le_mul_of_nonneg_left (le_trans hsum_some hsd) h2pow_pos.le
    _ ≤ 2 * (P.r n : ℝ) * δ :=
        mul_le_mul_of_nonneg_right h2r_le (le_trans (statDist_nonneg _ _) hsd)

private lemma finDist_ext {α : Type*} [Fintype α] {μ ν : FinDist α}
    (h : ∀ x, μ.prob x = ν.prob x) : μ = ν := by
  cases μ; cases ν
  simp only [FinDist.mk.injEq]
  funext x; exact h x

private lemma eventProb_pure {α : Type*} [Fintype α] [DecidableEq α]
    (a : α) (E : α → Bool) :
    eventProb (FinDist.pure a) E = if E a = true then 1 else 0 := by
  simp only [eventProb, FinDist.pure]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hne; simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma zkEstIter_eq_bernoulli {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PublicCoinZKProtocol M L εc εs εzk)
    (N : ∀ n, BitString n → BitString ((zkSampler P).mOut n) →
      FinDist (BitString ((zkSampler P).mIn n)))
    (n : ℕ) (x : BitString n) (k : ℕ)
    (z : ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) :
    zkEstIter P N n x k z =
      FinDist.bernoulli (zkGoodProb P N n x k z)
        ((zkEstIter P N n x k z).nonneg true)
        (le_trans (Finset.single_le_sum (fun b _ ↦ (zkEstIter P N n x k z).nonneg b)
          (Finset.mem_univ true)) (le_of_eq (zkEstIter P N n x k z).sum_eq_one)) := by
  refine finDist_ext fun b ↦ ?_
  cases b
  · have hsum := (zkEstIter P N n x k z).sum_eq_one
    rw [Fintype.sum_bool] at hsum
    simp only [FinDist.bernoulli, Bool.false_eq_true, ↓reduceIte, zkGoodProb]
    linarith
  · simp [FinDist.bernoulli, zkGoodProb]

/-- Chernoff error bounds for `zkEstIter`: on good `(k, z)` (`q ≥ 1/2`), empirical count
falls below `m/4` with prob `≤ exp(-m/64)`; on bad `(k, z)` (`q ≤ 1/6`), empirical count
reaches `≥ m/4` with prob `≤ exp(-m/144)`. -/
lemma lem_zk_est_error {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PublicCoinZKProtocol M L εc εs εzk)
    (N : ∀ n, BitString n → BitString ((zkSampler P).mOut n) →
      FinDist (BitString ((zkSampler P).mIn n)))
    (m : ℕ) (n : ℕ) (x : BitString n) (k : ℕ)
    (z : ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)) :
    (1 / 2 ≤ zkGoodProb P N n x k z →
      eventProb (FinDist.iid m (zkEstIter P N n x k z))
        (fun v ↦ decide (4 * countTrue v ≤ m)) ≤ Real.exp (-(m : ℝ) / 64)) ∧
    (zkGoodProb P N n x k z ≤ 1 / 6 →
      eventProb (FinDist.iid m (zkEstIter P N n x k z))
        (fun v ↦ decide (m ≤ 4 * countTrue v)) ≤ Real.exp (-(m : ℝ) / 144)) := by
  rw [zkEstIter_eq_bernoulli]
  set q := zkGoodProb P N n x k z
  have hq0 : 0 ≤ q := (zkEstIter P N n x k z).nonneg true
  have hq1 : q ≤ 1 := le_trans
    (Finset.single_le_sum (fun b _ ↦ (zkEstIter P N n x k z).nonneg b) (Finset.mem_univ true))
    (le_of_eq (zkEstIter P N n x k z).sum_eq_one)
  refine ⟨fun hge ↦ ?_, fun hle ↦ ?_⟩
  · have hmono : eventProb (FinDist.iid m (FinDist.bernoulli q hq0 hq1))
        (fun v ↦ decide (4 * countTrue v ≤ m)) ≤
      eventProb (FinDist.iid m (FinDist.bernoulli q hq0 hq1))
        (fun v ↦ decide ((countTrue v : ℝ) ≤ (3 / 4 : ℝ) * (m : ℝ) * q)) := by
      refine eventProb_mono _ _ _ fun v hv ↦ ?_
      simp only [decide_eq_true_eq] at hv ⊢
      have hv' : (4 : ℝ) * (countTrue v : ℝ) ≤ (m : ℝ) := by exact_mod_cast hv
      nlinarith
    have hch := chernoff_mult_below_quarter m hq0 hq1
    have hexp : Real.exp (-((m : ℝ) * q / 32)) ≤ Real.exp (-(m : ℝ) / 64) := by
      rw [Real.exp_le_exp]
      have hmq : (m : ℝ) * (1 / 2) ≤ (m : ℝ) * q :=
        mul_le_mul_of_nonneg_left hge (Nat.cast_nonneg m)
      linarith
    exact le_trans hmono (le_trans hch hexp)
  · have hmono : eventProb (FinDist.iid m (FinDist.bernoulli q hq0 hq1))
        (fun v ↦ decide (m ≤ 4 * countTrue v)) ≤
      eventProb (FinDist.iid m (FinDist.bernoulli q hq0 hq1))
        (fun v ↦ decide ((3 / 2 : ℝ) * (m : ℝ) * (1 / 6 : ℝ) ≤ (countTrue v : ℝ))) := by
      refine eventProb_mono _ _ _ fun v hv ↦ ?_
      simp only [decide_eq_true_eq] at hv ⊢
      have hv' : (m : ℝ) ≤ (4 : ℝ) * (countTrue v : ℝ) := by exact_mod_cast hv
      linarith
    have hch := chernoff_mult_above_half m hq0 hq1 (hle : q ≤ 1 / 6) (by norm_num)
    have hexp : Real.exp (-((m : ℝ) * (1 / 6 : ℝ) / 24)) ≤ Real.exp (-(m : ℝ) / 144) := by
      rw [Real.exp_le_exp]; ring_nf; rfl
    exact le_trans hmono (le_trans hch hexp)

/-- On simulated transcripts `Sim(x)`, `zkDistinguisher` outputs `1` with probability at most
`4 * r(n) * δ + exp (-M_est(n) / 64)`. -/
lemma lem_zk_dist_sim_prob {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PublicCoinZKProtocol M L εc εs εzk)
    (N : ∀ n, BitString n → BitString ((zkSampler P).mOut n) →
      FinDist (BitString ((zkSampler P).mIn n)))
    (M_est : ℕ → ℕ) (n : ℕ) (x : BitString n) {δ : ℝ}
    (hδ : statDist (samplerRealPair (zkSampler P) n x)
      (samplerExtrapPair (zkSampler P) N n x) ≤ δ) :
    eventProb (((FinDist.uniform (BitString (P.simRandLen n))).bind fun rS ↦
        FinDist.pure (P.sim n x rS)).bind fun tr ↦
      zkDistinguisher P N M_est (fun _ ↦ 1) (fun _ ↦ 4) n (x, tr)) id ≤
      4 * (P.r n : ℝ) * δ + Real.exp (-(M_est n : ℝ) / 64) := by
  have hround : ∀ k < P.r n,
      ∑ rS : BitString (P.simRandLen n),
        (FinDist.uniform (BitString (P.simRandLen n))).prob rS *
          (1 - zkGoodProb P N n x k (P.sim n x rS)) ≤
        2 * (P.r n : ℝ) * δ := by
    intro k hk
    have hsd := statDist_round_le P N n x hδ k hk
    let E : BitString (P.simRandLen n) × ZKTrans (P.r n) (P.msgLen n) (P.chalLen n) → Bool :=
      fun p ↦ decide (zkMaskPrefix k (P.sim n x p.1) = zkMaskPrefix k p.2)
    have hdiff := abs_eventProb_sub_le_statDist
      (zkRoundRealPair P n x k) (zkRoundExtrapPair P N n x k) E
    have h1 : eventProb (zkRoundRealPair P n x k) E = 1 := by
      simp only [zkRoundRealPair, eventProb_bind, eventProb_pure, E]
      have hterm : ∀ rS : BitString (P.simRandLen n),
          (if decide (zkMaskPrefix k (P.sim n x rS) =
              zkMaskPrefix k (zkMaskPrefix k (P.sim n x rS))) = true
            then (1 : ℝ) else 0) = 1 := by
        intro rS
        have hmask : zkMaskPrefix k (zkMaskPrefix k (P.sim n x rS)) =
            zkMaskPrefix k (P.sim n x rS) := by
          ext u v <;> by_cases hu : u.1 < k <;> simp [zkMaskPrefix, hu]
        simp [hmask]
      simp_rw [hterm, mul_one, (FinDist.uniform (BitString (P.simRandLen n))).sum_eq_one]
    have h2 : eventProb (zkRoundExtrapPair P N n x k) E =
        ∑ rS : BitString (P.simRandLen n),
          (FinDist.uniform (BitString (P.simRandLen n))).prob rS *
            zkGoodProb P N n x k (P.sim n x rS) := by
      simp only [zkRoundExtrapPair, zkGoodProb, zkEstIter, eventProb_bind, eventProb_pure, E]
      refine Finset.sum_congr rfl fun rS _ ↦ congrArg _ ?_
      have hmask : zkMaskPrefix k (zkMaskPrefix k (P.sim n x rS)) =
          zkMaskPrefix k (P.sim n x rS) := by
        ext u v <;> by_cases hu : u.1 < k <;> simp [zkMaskPrefix, hu]
      have hnround : zkNRound P N n x k (zkMaskPrefix k (P.sim n x rS)) =
          zkNRound P N n x k (P.sim n x rS) := by
        simp [zkNRound, hmask]
      rw [hnround]
      simp only [FinDist.bind, FinDist.pure]
      refine Finset.sum_congr rfl fun r' _ ↦ congrArg _ ?_
      simp [hmask, eq_comm]
    rw [h1, h2] at hdiff
    have hsum_eq : ∑ rS : BitString (P.simRandLen n),
        (FinDist.uniform (BitString (P.simRandLen n))).prob rS *
          (1 - zkGoodProb P N n x k (P.sim n x rS)) =
        1 - ∑ rS : BitString (P.simRandLen n),
          (FinDist.uniform (BitString (P.simRandLen n))).prob rS *
            zkGoodProb P N n x k (P.sim n x rS) := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib,
        (FinDist.uniform (BitString (P.simRandLen n))).sum_eq_one]
    rw [hsum_eq]
    exact le_trans (le_abs_self _) (le_trans hdiff hsd)
  have hinner : ∀ k < P.r n,
      ∑ rS : BitString (P.simRandLen n),
        (FinDist.uniform (BitString (P.simRandLen n))).prob rS *
          eventProb (FinDist.iid (M_est n) (zkEstIter P N n x k (P.sim n x rS)))
            (fun v ↦ decide (4 * countTrue v ≤ M_est n)) ≤
        4 * (P.r n : ℝ) * δ + Real.exp (-(M_est n : ℝ) / 64) := by
    intro k hk
    have hterm : ∀ rS : BitString (P.simRandLen n),
        eventProb (FinDist.iid (M_est n) (zkEstIter P N n x k (P.sim n x rS)))
          (fun v ↦ decide (4 * countTrue v ≤ M_est n)) ≤
          2 * (1 - zkGoodProb P N n x k (P.sim n x rS)) + Real.exp (-(M_est n : ℝ) / 64) := by
      intro rS
      by_cases hgood : 1 / 2 ≤ zkGoodProb P N n x k (P.sim n x rS)
      · have h1 := (lem_zk_est_error P N (M_est n) n x k (P.sim n x rS)).1 hgood
        have h2 : 0 ≤ 1 - zkGoodProb P N n x k (P.sim n x rS) := by
          have := le_trans (Finset.single_le_sum
            (fun b _ ↦ (zkEstIter P N n x k (P.sim n x rS)).nonneg b) (Finset.mem_univ true))
            (le_of_eq (zkEstIter P N n x k (P.sim n x rS)).sum_eq_one)
          change zkGoodProb P N n x k (P.sim n x rS) ≤ 1 at this
          linarith
        linarith
      · have h1 : eventProb (FinDist.iid (M_est n) (zkEstIter P N n x k (P.sim n x rS)))
            (fun v ↦ decide (4 * countTrue v ≤ M_est n)) ≤ 1 :=
          eventProb_le_one _ _
        have h2 : 1 ≤ 2 * (1 - zkGoodProb P N n x k (P.sim n x rS)) := by linarith
        linarith [Real.exp_pos (-(M_est n : ℝ) / 64)]
    calc ∑ rS, (FinDist.uniform (BitString (P.simRandLen n))).prob rS *
          eventProb (FinDist.iid (M_est n) (zkEstIter P N n x k (P.sim n x rS)))
            (fun v ↦ decide (4 * countTrue v ≤ M_est n))
        ≤ ∑ rS, (FinDist.uniform (BitString (P.simRandLen n))).prob rS *
            (2 * (1 - zkGoodProb P N n x k (P.sim n x rS)) +
              Real.exp (-(M_est n : ℝ) / 64)) := by
          refine Finset.sum_le_sum fun rS _ ↦ mul_le_mul_of_nonneg_left (hterm rS)
            ((FinDist.uniform _).nonneg rS)
      _ = 2 * ∑ rS, (FinDist.uniform (BitString (P.simRandLen n))).prob rS *
              (1 - zkGoodProb P N n x k (P.sim n x rS)) +
            Real.exp (-(M_est n : ℝ) / 64) := by
          have hmul : ∀ rS, (FinDist.uniform (BitString (P.simRandLen n))).prob rS *
              (2 * (1 - zkGoodProb P N n x k (P.sim n x rS)) + Real.exp (-(M_est n : ℝ) / 64)) =
              2 * ((FinDist.uniform (BitString (P.simRandLen n))).prob rS *
                (1 - zkGoodProb P N n x k (P.sim n x rS))) +
              (FinDist.uniform (BitString (P.simRandLen n))).prob rS *
                Real.exp (-(M_est n : ℝ) / 64) := fun rS ↦ by ring
          simp_rw [hmul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
            (FinDist.uniform (BitString (P.simRandLen n))).sum_eq_one, one_mul]
      _ ≤ 2 * (2 * (P.r n : ℝ) * δ) + Real.exp (-(M_est n : ℝ) / 64) := by
          linarith [hround k hk]
      _ = 4 * (P.r n : ℝ) * δ + Real.exp (-(M_est n : ℝ) / 64) := by ring
  rw [FinDist.bind_assoc]
  simp_rw [FinDist.pure_bind]
  rw [eventProb_bind]
  simp only [zkDistinguisher]
  have hswap :
      (∑ rS : BitString (P.simRandLen n),
        (FinDist.uniform (BitString (P.simRandLen n))).prob rS *
          eventProb (FinDist.bind (FinDist.uniform (BitString (zkRoundBits P n))) fun jBits ↦
            if bitsToNat jBits < P.r n then
              FinDist.bind (FinDist.iid (M_est n)
                (zkEstIter P N n x (bitsToNat jBits) (P.sim n x rS))) fun v ↦
                FinDist.pure (decide (4 * countTrue v ≤ 1 * M_est n))
            else FinDist.pure false) id) =
      ∑ jBits : BitString (zkRoundBits P n),
        (FinDist.uniform (BitString (zkRoundBits P n))).prob jBits *
          if bitsToNat jBits < P.r n then
            ∑ rS : BitString (P.simRandLen n),
              (FinDist.uniform (BitString (P.simRandLen n))).prob rS *
                eventProb (FinDist.iid (M_est n)
                  (zkEstIter P N n x (bitsToNat jBits) (P.sim n x rS)))
                  (fun v ↦ decide (4 * countTrue v ≤ M_est n))
          else 0 := by
    simp_rw [eventProb_bind, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun jBits _ ↦ ?_
    by_cases hk : bitsToNat jBits < P.r n
    · simp only [hk, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun rS _ ↦ ?_
      rw [eventProb_bind]
      simp_rw [eventProb_pure]
      simp only [eventProb, id_eq, one_mul, mul_ite, mul_one, mul_zero]
      rw [mul_left_comm]
    · simp only [hk, ↓reduceIte, eventProb_pure, mul_zero]
      simp
  rw [hswap]
  calc ∑ jBits : BitString (zkRoundBits P n),
        (FinDist.uniform (BitString (zkRoundBits P n))).prob jBits *
          (if bitsToNat jBits < P.r n then
            ∑ rS : BitString (P.simRandLen n),
              (FinDist.uniform (BitString (P.simRandLen n))).prob rS *
                eventProb (FinDist.iid (M_est n)
                  (zkEstIter P N n x (bitsToNat jBits) (P.sim n x rS)))
                  (fun v ↦ decide (4 * countTrue v ≤ M_est n))
          else 0)
      ≤ ∑ jBits : BitString (zkRoundBits P n),
          (FinDist.uniform (BitString (zkRoundBits P n))).prob jBits *
            (4 * (P.r n : ℝ) * δ + Real.exp (-(M_est n : ℝ) / 64)) := by
        refine Finset.sum_le_sum fun jBits _ ↦ mul_le_mul_of_nonneg_left ?_
          ((FinDist.uniform _).nonneg jBits)
        split_ifs with hk
        · exact hinner (bitsToNat jBits) hk
        · exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
              (le_trans (statDist_nonneg _ _) hδ)) (Real.exp_pos _).le
    _ = 4 * (P.r n : ℝ) * δ + Real.exp (-(M_est n : ℝ) / 64) := by
        rw [← Finset.sum_mul, (FinDist.uniform (BitString (zkRoundBits P n))).sum_eq_one,
          one_mul]

/-- Catching bad rounds: for any transcript distribution `μ` and round `k < P.r n`, if
`zkGoodProb ≤ 1/6`, `zkDistinguisher` outputs `1` when picking `k` with prob `≥ 1 - exp(-m/144)`. -/
lemma lem_zk_dist_catch_good {M : CompModel} {L : Lang} {εc εs εzk : ℕ → ℝ}
    (P : PublicCoinZKProtocol M L εc εs εzk)
    (N : ∀ n, BitString n → BitString ((zkSampler P).mOut n) →
      FinDist (BitString ((zkSampler P).mIn n)))
    (M_est : ℕ → ℕ) (hm : ∀ n, 1 ≤ M_est n)
    (μ : ∀ n, BitString n → FinDist (ZKTrans (P.r n) (P.msgLen n) (P.chalLen n)))
    (n : ℕ) (x : BitString n) (k : ℕ) (hk : k < P.r n) :
    eventProb (μ n x) (fun tr ↦ decide (zkGoodProb P N n x k tr ≤ 1 / 6)) ≤
      (2 * (P.r n : ℝ)) / (1 - Real.exp (-(M_est n : ℝ) / 144)) *
        eventProb ((μ n x).bind fun tr ↦
          zkDistinguisher P N M_est (fun _ ↦ 1) (fun _ ↦ 4) n (x, tr)) id := by
  have hm_pos : (0 : ℝ) < M_est n := Nat.cast_pos.mpr (hm n)
  have hexp_lt : Real.exp (-(M_est n : ℝ) / 144) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  have hden_pos : 0 < 1 - Real.exp (-(M_est n : ℝ) / 144) := sub_pos.mpr hexp_lt
  have hk_pow : k < 2 ^ zkRoundBits P n :=
    lt_of_lt_of_le hk (Nat.le_pow_clog (by norm_num) (P.r n))
  let kBits := natToBits (zkRoundBits P n) k
  have hkBits : bitsToNat kBits = k := bitsToNat_natToBits hk_pow
  have hpow_lt : (2 ^ zkRoundBits P n : ℝ) < 2 * (P.r n : ℝ) := by
    exact_mod_cast pow_clog_two_lt_two_mul (P.r_pos n)
  have h2pow_pos : (0 : ℝ) < 2 ^ zkRoundBits P n := by positivity
  have hpoint : ∀ tr : ZKTrans (P.r n) (P.msgLen n) (P.chalLen n),
      (if decide (zkGoodProb P N n x k tr ≤ 1 / 6) = true then (1 : ℝ) else 0) *
          (1 - Real.exp (-(M_est n : ℝ) / 144)) ≤
        (2 * (P.r n : ℝ)) *
          eventProb (zkDistinguisher P N M_est (fun _ ↦ 1) (fun _ ↦ 4) n (x, tr)) id := by
    intro tr
    by_cases hbad : zkGoodProb P N n x k tr ≤ 1 / 6
    · simp only [hbad, decide_true, ↓reduceIte, one_mul]
      have hch := (lem_zk_est_error P N (M_est n) n x k tr).2 hbad
      have hge : 1 - Real.exp (-(M_est n : ℝ) / 144) ≤
          eventProb (FinDist.iid (M_est n) (zkEstIter P N n x k tr))
            (fun v ↦ decide (4 * countTrue v ≤ M_est n)) := by
        have hcomp := eventProb_compl (FinDist.iid (M_est n) (zkEstIter P N n x k tr))
          (fun v ↦ decide (4 * countTrue v ≤ M_est n))
        have hmono : eventProb (FinDist.iid (M_est n) (zkEstIter P N n x k tr))
              (fun v ↦ !decide (4 * countTrue v ≤ M_est n)) ≤
            eventProb (FinDist.iid (M_est n) (zkEstIter P N n x k tr))
              (fun v ↦ decide (M_est n ≤ 4 * countTrue v)) := by
          refine eventProb_mono _ _ _ fun v hv ↦ ?_
          simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hv ⊢
          omega
        linarith
      have hdist_ge : (1 / (2 ^ zkRoundBits P n : ℝ)) *
            (1 - Real.exp (-(M_est n : ℝ) / 144)) ≤
          eventProb (zkDistinguisher P N M_est (fun _ ↦ 1) (fun _ ↦ 4) n (x, tr)) id := by
        simp only [zkDistinguisher, eventProb_bind]
        have hsingle :
            (FinDist.uniform (BitString (zkRoundBits P n))).prob kBits *
              eventProb (if bitsToNat kBits < P.r n then
                (FinDist.iid (M_est n) (zkEstIter P N n x (bitsToNat kBits) tr)).bind fun v ↦
                  FinDist.pure (decide (4 * countTrue v ≤ 1 * M_est n))
                else FinDist.pure false) id ≤
              ∑ jBits : BitString (zkRoundBits P n),
                (FinDist.uniform (BitString (zkRoundBits P n))).prob jBits *
                  eventProb (if bitsToNat jBits < P.r n then
                    (FinDist.iid (M_est n) (zkEstIter P N n x (bitsToNat jBits) tr)).bind fun v ↦
                      FinDist.pure (decide (4 * countTrue v ≤ 1 * M_est n))
                    else FinDist.pure false) id :=
          Finset.single_le_sum (f := fun jBits : BitString (zkRoundBits P n) ↦
            (FinDist.uniform (BitString (zkRoundBits P n))).prob jBits *
              eventProb (if bitsToNat jBits < P.r n then
                (FinDist.iid (M_est n) (zkEstIter P N n x (bitsToNat jBits) tr)).bind fun v ↦
                  FinDist.pure (decide (4 * countTrue v ≤ 1 * M_est n))
                else FinDist.pure false) id)
            (fun j _ ↦ mul_nonneg ((FinDist.uniform _).nonneg j) (eventProb_nonneg _ _))
            (Finset.mem_univ kBits)
        rw [hkBits] at hsingle
        simp only [hk, ↓reduceIte, eventProb_bind, eventProb_pure, id_eq, one_mul] at hsingle
        have hunif : (FinDist.uniform (BitString (zkRoundBits P n))).prob kBits =
            1 / (2 ^ zkRoundBits P n : ℝ) := by
          simp [FinDist.uniform]
        rw [hunif] at hsingle
        have hev : (∑ x_1, (FinDist.iid (M_est n) (zkEstIter P N n x k tr)).prob x_1 *
              if decide (4 * countTrue x_1 ≤ M_est n) = true then (1 : ℝ) else 0) =
            eventProb (FinDist.iid (M_est n) (zkEstIter P N n x k tr))
              (fun v ↦ decide (4 * countTrue v ≤ M_est n)) := by
          simp [eventProb]
        rw [hev] at hsingle
        simp only [one_mul]
        exact le_trans (mul_le_mul_of_nonneg_left hge (by positivity)) hsingle
      calc 1 - Real.exp (-(M_est n : ℝ) / 144)
          = (2 ^ zkRoundBits P n : ℝ) * ((1 / (2 ^ zkRoundBits P n : ℝ)) *
              (1 - Real.exp (-(M_est n : ℝ) / 144))) := by field_simp [h2pow_pos.ne']
        _ ≤ (2 ^ zkRoundBits P n : ℝ) *
              eventProb (zkDistinguisher P N M_est (fun _ ↦ 1) (fun _ ↦ 4) n (x, tr)) id :=
            mul_le_mul_of_nonneg_left hdist_ge h2pow_pos.le
        _ ≤ (2 * (P.r n : ℝ)) *
              eventProb (zkDistinguisher P N M_est (fun _ ↦ 1) (fun _ ↦ 4) n (x, tr)) id :=
            mul_le_mul_of_nonneg_right hpow_lt.le (eventProb_nonneg _ _)
    · simp only [hbad, decide_false, Bool.false_eq_true, ↓reduceIte, zero_mul]
      exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (eventProb_nonneg _ _)
  have hsum : eventProb (μ n x) (fun tr ↦ decide (zkGoodProb P N n x k tr ≤ 1 / 6)) *
        (1 - Real.exp (-(M_est n : ℝ) / 144)) ≤
      (2 * (P.r n : ℝ)) *
        eventProb ((μ n x).bind fun tr ↦
          zkDistinguisher P N M_est (fun _ ↦ 1) (fun _ ↦ 4) n (x, tr)) id := by
    rw [eventProb_bind, Finset.mul_sum]
    have hlhs : eventProb (μ n x) (fun tr ↦ decide (zkGoodProb P N n x k tr ≤ 1 / 6)) *
          (1 - Real.exp (-(M_est n : ℝ) / 144)) =
        ∑ tr : ZKTrans (P.r n) (P.msgLen n) (P.chalLen n),
          (μ n x).prob tr *
            ((if decide (zkGoodProb P N n x k tr ≤ 1 / 6) = true then (1 : ℝ) else 0) *
              (1 - Real.exp (-(M_est n : ℝ) / 144))) := by
      simp only [eventProb, Finset.sum_mul]
      refine Finset.sum_congr rfl fun tr _ ↦ by split_ifs <;> ring
    rw [hlhs]
    refine Finset.sum_le_sum fun tr _ ↦ ?_
    have hp := hpoint tr
    have hprob := (μ n x).nonneg tr
    have hle := mul_le_mul_of_nonneg_left hp hprob
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
  linarith

end

end Papers.arxiv_2602_17651
