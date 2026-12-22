/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gunnar Evermann
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuwen Zhou, "A Little Advice Suffices:
   Diffie-Hellman Is as Hard as Discrete Logarithm", arXiv:2611.22290 (v1),
   https://arxiv.org/abs/2611.22290. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_22290.BlackBoxField
public import Papers.arxiv_2611_22290.CantorBBF
public import Papers.arxiv_2611_22290.HiddenPohligHellman
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.ModEq

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic.Ring

/-!
# Maurer's Reduction via Genus-2 Jacobians (`sec_reduction.tex`, Theorem 1)

Formalizes Steps 1–3 of Maurer's reduction (`sec_reduction.tex:8–72`) and
Theorem 1 (`thm:main`, `main.tex:103–108`) of Yuwen Zhou (`arXiv:2611.22290v1`),
parameterized over a `Genus2CurveData p` advice record:
1. Advice size: `5 ℓ + 4 (4 ℓ + 2) + 4 (2 ℓ + 1) + ℓ = 30 ℓ + 12` bits.
2. Step 1 (embedding): `f(a + r) = b²` embeds `a + r` as the Mumford divisor
   `D = affineMumford σ.f (a + r) b` in `J_f(𝔽_p)` (computed via `bbfSqrt` and
   `bbfAffineMumford` in `EncodedMumford Enc`, with at least `p / 3` valid shifts `r`
   when `150 ≤ p`).
3. Step 2 (Sylow Pohlig–Hellman): `bbfHiddenPohligHellman` / `hiddenPohligHellman`
   recovers `κ_{i,q} < q^{v_q(n_i)}` for each prime `q ∣ N`.
4. Step 3 (CRT reconstruction): CRT yields `k_i < n_i` with `E = ∑_i k_i • B_i = D`,
   and reading off `-(σ.toMumford E).u.coeff 0 - r` recovers `a`.
-/

namespace Papers.arxiv_2611_22290

public section

/-- An integer `n ≥ 1` is `y`-smooth iff all its prime factors are `≤ y`
(`sec_prelim.tex:36`). -/
def IsYSmooth (y n : ℕ) : Prop :=
  0 < n ∧ ∀ q : ℕ, q.Prime → q ∣ n → q ≤ y

/-- Advice bit-length formula `5ℓ + 4(4ℓ + 2) + 4(2ℓ + 1) + ℓ = 30ℓ + 12`
(`sec_reduction.tex:15–16`). -/
def adviceBitBudget (ℓ : ℕ) : ℕ :=
  5 * ℓ + 4 * (4 * ℓ + 2) + 4 * (2 * ℓ + 1) + ℓ

theorem adviceBitBudget_eq (ℓ : ℕ) : adviceBitBudget ℓ = 30 * ℓ + 12 := by
  simp only [adviceBitBudget]
  ring

/-- Genus-2 Jacobian advice record `σ_p` for prime `p`
(`sec_reduction.tex:8–29`): a squarefree monic quintic `f ∈ 𝔽_p[X]`, a 4-generator basis
`(B_1, …, B_4)` of `J_f(𝔽_p)` with `n_1 ∣ n_2 ∣ n_3 ∣ n_4`, a quadratic
non-residue `ξ`, and an explicit group isomorphism `toMumford : J ≃ ReducedMumford (ZMod p) f`
intertwining `0`, `+`, `-` with Cantor's algorithm. -/
structure Genus2CurveData (p : ℕ) [Fact p.Prime] where
  /-- Jacobian group `J_f(𝔽_p)`. -/
  J : Type*
  /-- `AddCommGroup` instance on `J`. -/
  [addCommGroup : AddCommGroup J]
  /-- `DecidableEq` instance on `J`. -/
  [decEq : DecidableEq J]
  /-- Quintic polynomial `f ∈ 𝔽_p[X]`. -/
  f : Polynomial (ZMod p)
  /-- `f` is monic. -/
  f_monic : f.Monic
  /-- `f` has degree `5`. -/
  f_deg : f.natDegree = 5
  /-- `f` is squarefree (defines a smooth genus-2 hyperelliptic curve). -/
  f_sqfree : Squarefree f
  /-- Basis orders `n₁, n₂, n₃, n₄`. -/
  orders : Fin 4 → ℕ
  /-- Each `n_i` is positive. -/
  orders_pos : ∀ i : Fin 4, 0 < orders i
  /-- Divisibility chain `n_0 ∣ n_1 ∣ n_2 ∣ n_3`. -/
  orders_dvd : orders 0 ∣ orders 1 ∧ orders 1 ∣ orders 2 ∧ orders 2 ∣ orders 3
  /-- Basis elements `B_0, …, B_3`. -/
  basis : Fin 4 → J
  /-- Exact additive order of each basis element. -/
  order_basis : ∀ i : Fin 4, addOrderOf (basis i) = orders i
  /-- Unique direct-sum representation `J = ⨁_i ⟨B_i⟩`. -/
  unique_repr : ∀ D : J, ∃! k : Fin 4 → ℕ, (∀ i, k i < orders i) ∧ D = ∑ i, k i • basis i
  /-- Quadratic non-residue `ξ ∈ 𝔽_p`. -/
  ξ : ZMod p
  /-- `ξ` is not a square in `𝔽_p`. -/
  ξ_nonsquare : ¬IsSquare ξ
  /-- Equivalence between `J` and reduced Mumford divisors `(u, v)` on `y² = f(x)`. -/
  toMumford : J ≃ ReducedMumford (ZMod p) f
  /-- `0 ∈ J` corresponds to `(1, 0)`. -/
  toMumford_zero : toMumford 0 = ReducedMumford.zero f
  /-- Addition in `J` corresponds to Cantor's composition + reduction algorithm. -/
  toMumford_add : ∀ x y : J,
    toMumford (x + y) = cantorAdd f f_deg (toMumford x) (toMumford y)
  /-- Negation in `J` corresponds to `-(u, v) = (u, -v)`. -/
  toMumford_neg : ∀ x : J,
    toMumford (-x) = cantorNeg f (toMumford x)
  /-- Weil-bound lower bound on good shifts: for `p ≥ 150`, at least `p / 3` elements
  `r ∈ 𝔽_p` make `f(r)` a square (`sec_reduction.tex:26–27`). -/
  weil_density : 150 ≤ p →
    p ≤ 3 * (Finset.univ.filter fun r : ZMod p ↦ IsSquare (f.eval r)).card

attribute [instance] Genus2CurveData.addCommGroup Genus2CurveData.decEq

/-- Total Jacobian order `N = n_1 n_2 n_3 n_4` (`sec_reduction.tex:17`). -/
def Genus2CurveData.totalOrder {p : ℕ} [Fact p.Prime] (σ : Genus2CurveData p) : ℕ :=
  ∏ i : Fin 4, σ.orders i

theorem Genus2CurveData.totalOrder_pos {p : ℕ} [Fact p.Prime] (σ : Genus2CurveData p) :
    0 < σ.totalOrder :=
  Finset.prod_pos fun i _ ↦ σ.orders_pos i

/-- Cofactor `N_q = N / q^{v_q(N)}` for a prime `q` (`sec_reduction.tex:56`). -/
def sylowCofactor (N q : ℕ) : ℕ :=
  N / q ^ (N.factorization q)

private lemma sylowCofactor_mul_pow {N q : ℕ} :
    sylowCofactor N q * q ^ (N.factorization q) = N := by
  rw [sylowCofactor, Nat.div_mul_cancel (Nat.ordProj_dvd N q)]

private lemma sylowCofactor_pos {N q : ℕ} (hN : 0 < N) : 0 < sylowCofactor N q := by
  have hmul : sylowCofactor N q * q ^ (N.factorization q) = N := sylowCofactor_mul_pow
  rcases Nat.eq_zero_or_pos (sylowCofactor N q) with h0 | hpos
  · rw [h0, zero_mul] at hmul; omega
  · exact hpos

private lemma sylowCofactor_coprime {N q : ℕ} (hN : 0 < N) (hq : q.Prime) :
    Nat.Coprime (sylowCofactor N q) q := by
  rw [sylowCofactor]
  exact (Nat.coprime_ordCompl hq hN.ne').symm

/-- Every element `D ∈ σ.J` is annihilated by `N = σ.totalOrder`. -/
private lemma totalOrder_nsmul_eq_zero {p : ℕ} [Fact p.Prime] (σ : Genus2CurveData p)
    (D : σ.J) : σ.totalOrder • D = 0 := by
  obtain ⟨k, ⟨_, hD⟩, _⟩ := σ.unique_repr D
  rw [hD, Finset.smul_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hdvd : σ.orders i ∣ σ.totalOrder :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  obtain ⟨c, hc⟩ := hdvd
  rw [smul_comm, hc, mul_comm, mul_nsmul', ← σ.order_basis i, addOrderOf_nsmul_eq_zero,
    smul_zero, smul_zero]

/-- The `q`-Sylow subgroup of `σ.J`: `{x ∈ σ.J | q^{v_q(N)} • x = 0}`. -/
def qSylowSubgroup {p : ℕ} [Fact p.Prime] (σ : Genus2CurveData p) (q : ℕ) :
    AddSubgroup σ.J where
  carrier := {x | (q ^ (σ.totalOrder.factorization q)) • x = 0}
  zero_mem' := by simp
  add_mem' := fun hx hy ↦ by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [smul_add, hx, hy, add_zero]
  neg_mem' := fun hx ↦ by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [smul_neg, hx, neg_zero]

private lemma sylowCofactor_nsmul_mem {p : ℕ} [Fact p.Prime] (σ : Genus2CurveData p)
    (q : ℕ) (x : σ.J) : sylowCofactor σ.totalOrder q • x ∈ qSylowSubgroup σ q := by
  change (q ^ (σ.totalOrder.factorization q)) • (sylowCofactor σ.totalOrder q • x) = 0
  rw [← mul_nsmul', mul_comm, sylowCofactor_mul_pow]
  exact totalOrder_nsmul_eq_zero σ x

private lemma ordCompl_dvd_sylowCofactor {p : ℕ} [Fact p.Prime] (σ : Genus2CurveData p)
    {q : ℕ} (hq : q.Prime) (i : Fin 4) :
    σ.orders i / q ^ ((σ.orders i).factorization q) ∣ sylowCofactor σ.totalOrder q := by
  set N := σ.totalOrder
  set n := σ.orders i
  set v := n.factorization q
  have hN_pos : 0 < N := σ.totalOrder_pos
  have hn_pos : 0 < n := σ.orders_pos i
  have hdvd : n ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hv_le : v ≤ N.factorization q :=
    (Nat.factorization_le_iff_dvd hn_pos.ne' hN_pos.ne').mpr hdvd q
  have hpow_dvd_n : q ^ v ∣ n := Nat.ordProj_dvd n q
  have h1 : n / q ^ v ∣ N / q ^ v := by
    apply Nat.dvd_of_mul_dvd_mul_right (pow_pos hq.pos v)
    rw [Nat.div_mul_cancel hpow_dvd_n,
      Nat.div_mul_cancel ((Nat.pow_dvd_pow q hv_le).trans (Nat.ordProj_dvd N q))]
    exact hdvd
  have h2 : N / q ^ v = sylowCofactor N q * q ^ (N.factorization q - v) := by
    apply Nat.mul_right_cancel (pow_pos hq.pos v)
    rw [Nat.div_mul_cancel ((Nat.pow_dvd_pow q hv_le).trans (Nat.ordProj_dvd N q)),
      mul_assoc, ← pow_add, show N.factorization q - v + v = N.factorization q by omega,
      sylowCofactor_mul_pow]
  rw [h2] at h1
  exact ((Nat.coprime_ordCompl hq hn_pos.ne').symm.pow_right _).dvd_of_dvd_mul_right h1

private lemma qSylow_basis_order {p : ℕ} [Fact p.Prime] (σ : Genus2CurveData p)
    {q : ℕ} (hq : q.Prime) (i : Fin 4) :
    addOrderOf (⟨sylowCofactor σ.totalOrder q • σ.basis i,
      sylowCofactor_nsmul_mem σ q (σ.basis i)⟩ : qSylowSubgroup σ q) =
      q ^ ((σ.orders i).factorization q) := by
  set N := σ.totalOrder
  set n := σ.orders i
  set v := n.factorization q
  have hN_pos : 0 < N := σ.totalOrder_pos
  have hn_pos : 0 < n := σ.orders_pos i
  have hcop : Nat.Coprime (sylowCofactor N q) q := sylowCofactor_coprime hN_pos hq
  have hcop_pow : Nat.Coprime (sylowCofactor N q) (q ^ v) := hcop.pow_right v
  have hsub_ord : addOrderOf (⟨sylowCofactor N q • σ.basis i,
      sylowCofactor_nsmul_mem σ q (σ.basis i)⟩ : qSylowSubgroup σ q) =
      addOrderOf (sylowCofactor N q • σ.basis i) :=
    (AddSubgroup.addOrderOf_coe ⟨sylowCofactor N q • σ.basis i,
      sylowCofactor_nsmul_mem σ q (σ.basis i)⟩).symm
  rw [hsub_ord, addOrderOf_eq_iff (pow_pos hq.pos v)]
  have hpow_dvd_n : q ^ v ∣ n := Nat.ordProj_dvd n q
  have hordCompl_dvd_Nq := ordCompl_dvd_sylowCofactor σ hq i
  refine ⟨?_, fun m hm_lt hm_pos hm_zero ↦ ?_⟩
  · have hdvd : n ∣ q ^ v * sylowCofactor N q := by
      conv_lhs => rw [← Nat.mul_div_cancel' hpow_dvd_n]
      exact mul_dvd_mul_left _ hordCompl_dvd_Nq
    rcases hdvd with ⟨k, hk⟩
    rw [← mul_nsmul', hk, mul_comm n k, mul_nsmul']
    have hzero : n • σ.basis i = 0 := by
      rw [← show addOrderOf (σ.basis i) = n from σ.order_basis i, addOrderOf_nsmul_eq_zero]
    simp [hzero]
  · rw [← mul_nsmul', ← addOrderOf_dvd_iff_nsmul_eq_zero,
      show addOrderOf (σ.basis i) = n from σ.order_basis i] at hm_zero
    have h1 : q ^ v ∣ m * sylowCofactor N q := hpow_dvd_n.trans hm_zero
    have h2 : q ^ v ∣ m := hcop_pow.symm.dvd_of_dvd_mul_right h1
    exact absurd (Nat.le_of_dvd hm_pos h2) (not_le_of_gt hm_lt)

private lemma basis_modEq_of_sum_eq_curve {p : ℕ} [Fact p.Prime] (σ : Genus2CurveData p)
    (a b : Fin 4 → ℕ)
    (hsum : ∑ i : Fin 4, a i • σ.basis i = ∑ i : Fin 4, b i • σ.basis i) :
    ∀ i : Fin 4, a i % σ.orders i = b i % σ.orders i := by
  let R := ∑ i : Fin 4, a i • σ.basis i
  have hmod_smul : ∀ i c, c • σ.basis i = (c % σ.orders i) • σ.basis i := fun i c ↦ by
    have hord : σ.orders i • σ.basis i = 0 := by
      rw [← σ.order_basis i, addOrderOf_nsmul_eq_zero]
    conv_lhs =>
      rw [← Nat.div_add_mod c (σ.orders i), add_nsmul, mul_nsmul', smul_comm, hord,
        smul_zero, zero_add]
  have hRa : R = ∑ i : Fin 4, (a i % σ.orders i) • σ.basis i :=
    Finset.sum_congr rfl fun i _ ↦ hmod_smul i (a i)
  have hRb : R = ∑ i : Fin 4, (b i % σ.orders i) • σ.basis i := by
    dsimp only [R]; rw [hsum]
    exact Finset.sum_congr rfl fun i _ ↦ hmod_smul i (b i)
  obtain ⟨κ, _, huniq⟩ := σ.unique_repr R
  have h1 := huniq (fun i ↦ a i % σ.orders i) ⟨fun i ↦ Nat.mod_lt _ (σ.orders_pos i), hRa⟩
  have h2 := huniq (fun i ↦ b i % σ.orders i) ⟨fun i ↦ Nat.mod_lt _ (σ.orders_pos i), hRb⟩
  intro i
  exact congrFun (h1.trans h2.symm) i

/-- The `q`-Sylow basis `C_{i,q} = N_q • B_i` forms an `AbelianQGroupBasis`
for `qSylowSubgroup σ q` (`sec_reduction.tex:56–59`). -/
noncomputable def qSylowBasis {p : ℕ} [Fact p.Prime] (σ : Genus2CurveData p)
    {q : ℕ} (hq : q.Prime) :
    AbelianQGroupBasis (qSylowSubgroup σ q) q 4 (fun i ↦ (σ.orders i).factorization q) where
  q_prime := hq
  basis := fun i ↦ ⟨sylowCofactor σ.totalOrder q • σ.basis i,
    sylowCofactor_nsmul_mem σ q (σ.basis i)⟩
  order_basis := qSylow_basis_order σ hq
  unique_repr := fun ⟨R, hR⟩ ↦ by
    obtain ⟨k, ⟨hk_lt, hRk⟩, _⟩ := σ.unique_repr R
    set N := σ.totalOrder
    have hN_pos : 0 < N := σ.totalOrder_pos
    have hcop : Nat.Coprime (sylowCofactor N q) q := sylowCofactor_coprime hN_pos hq
    have hdiv_compl : ∀ i : Fin 4, σ.orders i / q ^ ((σ.orders i).factorization q) ∣ k i := by
      intro i
      have h0 : ∑ j : Fin 4, (q ^ (N.factorization q) * k j) • σ.basis j = 0 := by
        calc ∑ j : Fin 4, (q ^ (N.factorization q) * k j) • σ.basis j
            = (q ^ (N.factorization q)) • ∑ j : Fin 4, k j • σ.basis j := by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [mul_nsmul']
          _ = (q ^ (N.factorization q)) • R := by rw [← hRk]
          _ = 0 := hR
      have hmod := basis_modEq_of_sum_eq_curve σ _ (fun _ ↦ 0) (by simpa using h0) i
      rw [Nat.zero_mod] at hmod
      have hdvd_prod : σ.orders i ∣ q ^ (N.factorization q) * k i :=
        Nat.dvd_of_mod_eq_zero hmod
      set v := (σ.orders i).factorization q
      have hdvd_split : (σ.orders i / q ^ v) ∣ q ^ (N.factorization q) * k i :=
        (Nat.div_dvd_of_dvd (Nat.ordProj_dvd (σ.orders i) q)).trans hdvd_prod
      have hcop_i : Nat.Coprime (σ.orders i / q ^ v) (q ^ (N.factorization q)) :=
        (Nat.coprime_ordCompl hq (σ.orders_pos i).ne').symm.pow_right _
      exact hcop_i.dvd_of_dvd_mul_left hdvd_split
    let κ : Fin 4 → ℕ := fun i ↦
      let v := (σ.orders i).factorization q
      let M := σ.orders i / q ^ v
      let L := sylowCofactor N q / M
      ((k i / M : ℕ) * Nat.gcdA L (q ^ v)).natMod (q ^ v)
    have hκ_lt : ∀ i, κ i < q ^ ((σ.orders i).factorization q) := fun i ↦
      Int.natMod_lt (pow_pos hq.pos _).ne'
    have hκ_mul : ∀ i, (κ i * sylowCofactor N q) % σ.orders i = k i := by
      intro i
      set n := σ.orders i
      set v := n.factorization q
      set M := n / q ^ v
      set L := sylowCofactor N q / M
      have hM_dvd_Nq : M ∣ sylowCofactor N q := ordCompl_dvd_sylowCofactor σ hq i
      have hML : M * L = sylowCofactor N q := Nat.mul_div_cancel' hM_dvd_Nq
      have hMn : M * q ^ v = n := Nat.div_mul_cancel (Nat.ordProj_dvd n q)
      have hL_dvd : L ∣ sylowCofactor N q := ⟨M, by rw [← hML, mul_comm]⟩
      have hcop_L : Nat.Coprime L (q ^ v) :=
        (hcop.pow_right v).coprime_dvd_left hL_dvd
      have hbez : (L : ℤ) * Nat.gcdA L (q ^ v) ≡ 1 [ZMOD (q ^ v : ℕ)] := by
        have h := Nat.gcd_eq_gcd_ab L (q ^ v)
        rw [hcop_L.gcd_eq_one] at h
        rw [Int.modEq_iff_dvd]
        refine ⟨L.gcdB (q ^ v), ?_⟩
        push_cast at h ⊢
        linarith
      have hκ_int : ((κ i : ℤ) * L) ≡ (k i / M : ℕ) [ZMOD (q ^ v : ℕ)] := by
        have hnatMod : (κ i : ℤ) ≡ (k i / M : ℕ) * Nat.gcdA L (q ^ v) [ZMOD (q ^ v : ℕ)] := by
          have hz : (0 : ℤ) ≤ ((k i / M : ℕ) * Nat.gcdA L (q ^ v)) % (q ^ v : ℤ) :=
            Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (pow_pos hq.pos v).ne')
          dsimp only [κ]
          rw [Int.natMod, Int.toNat_of_nonneg hz]
          exact Int.mod_modEq _ _
        calc ((κ i : ℤ) * L)
            ≡ ((k i / M : ℕ) * Nat.gcdA L (q ^ v)) * L [ZMOD (q ^ v : ℕ)] :=
              hnatMod.mul_right _
          _ = (k i / M : ℕ) * ((L : ℤ) * Nat.gcdA L (q ^ v)) := by ring
          _ ≡ (k i / M : ℕ) * 1 [ZMOD (q ^ v : ℕ)] := hbez.mul_left _
          _ = (k i / M : ℕ) := mul_one _
      have hmod_qv : κ i * L ≡ k i / M [MOD q ^ v] := Int.natCast_modEq_iff.mp hκ_int
      have hmod_n : κ i * (M * L) ≡ M * (k i / M) [MOD M * q ^ v] := by
        rw [← mul_assoc, mul_comm (κ i) M, mul_assoc]
        rw [Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
        exact congrArg (M * ·) hmod_qv
      rw [hML, Nat.mul_div_cancel' (hdiv_compl i), hMn] at hmod_n
      rw [hmod_n, Nat.mod_eq_of_lt (hk_lt i)]
    refine ⟨κ, ⟨hκ_lt, ?_⟩, ?_⟩
    · apply Subtype.ext
      change R = ∑ i : Fin 4, κ i • (sylowCofactor N q • σ.basis i)
      rw [hRk]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_nsmul']
      have hord : σ.orders i • σ.basis i = 0 := by
        rw [← σ.order_basis i, addOrderOf_nsmul_eq_zero]
      conv_rhs =>
        rw [← Nat.div_add_mod (κ i * sylowCofactor N q) (σ.orders i), add_nsmul, mul_nsmul',
          smul_comm, hord, smul_zero, zero_add, hκ_mul i]
    · intro κ' ⟨hκ'_lt, hRκ'⟩
      have hval := congrArg Subtype.val hRκ'
      change R = ∑ i : Fin 4, κ' i • (sylowCofactor N q • σ.basis i) at hval
      rw [hRk] at hval
      have hsum_eq : ∑ i : Fin 4, (κ' i * sylowCofactor N q) • σ.basis i =
          ∑ i : Fin 4, (κ i * sylowCofactor N q) • σ.basis i := by
        refine (Finset.sum_congr rfl fun i _ ↦ mul_nsmul' _ _ _).trans ?_
        rw [← hval]
        calc ∑ i : Fin 4, k i • σ.basis i
            = ∑ i : Fin 4, ((κ i * sylowCofactor N q) % σ.orders i) • σ.basis i :=
              Finset.sum_congr rfl fun i _ ↦ by rw [hκ_mul i]
          _ = ∑ i : Fin 4, (κ i * sylowCofactor N q) • σ.basis i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hord : σ.orders i • σ.basis i = 0 := by
                rw [← σ.order_basis i, addOrderOf_nsmul_eq_zero]
              conv_rhs =>
                rw [← Nat.div_add_mod (κ i * sylowCofactor N q) (σ.orders i), add_nsmul,
                  mul_nsmul', smul_comm, hord, smul_zero, zero_add]
      have hmod := basis_modEq_of_sum_eq_curve σ _ _ hsum_eq
      ext i
      set n := σ.orders i
      set v := n.factorization q
      set M := n / q ^ v
      set L := sylowCofactor N q / M
      have hM_dvd_Nq : M ∣ sylowCofactor N q := ordCompl_dvd_sylowCofactor σ hq i
      have hML : M * L = sylowCofactor N q := Nat.mul_div_cancel' hM_dvd_Nq
      have hMn : M * q ^ v = n := Nat.div_mul_cancel (Nat.ordProj_dvd n q)
      have hM_pos : 0 < M := Nat.div_pos (Nat.le_of_dvd (σ.orders_pos i)
        (Nat.ordProj_dvd n q)) (pow_pos hq.pos v)
      have hmod_i : κ' i * (M * L) % (M * q ^ v) = κ i * (M * L) % (M * q ^ v) := by
        rw [hML, hMn]; exact hmod i
      rw [← mul_assoc, mul_comm (κ' i) M, mul_assoc,
        ← mul_assoc (κ i) M L, mul_comm (κ i) M, mul_assoc,
        Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hmod_i
      have hdiv_eq := Nat.eq_of_mul_eq_mul_left hM_pos hmod_i
      have hcop_L : Nat.Coprime L (q ^ v) :=
        (hcop.pow_right v).coprime_dvd_left ⟨M, by rw [← hML, mul_comm]⟩
      have hmod_L : κ' i * L ≡ κ i * L [MOD q ^ v] := hdiv_eq
      have hmod_res := hmod_L.cancel_right_of_coprime hcop_L.symm
      rwa [Nat.ModEq, Nat.mod_eq_of_lt (hκ'_lt i), Nat.mod_eq_of_lt (hκ_lt i)] at hmod_res

/-- Chinese Remainder Theorem over a list of pairwise coprime moduli (`sec_reduction.tex:62–63`). -/
noncomputable def crtList (rem : ℕ → ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (q, m) :: rest =>
    let rRest := crtList rem rest
    let mRest := (rest.map Prod.snd).prod
    if h : Nat.Coprime m mRest then
      (Nat.chineseRemainder h (rem q) rRest).val
    else 0

lemma crtList_spec (rem : ℕ → ℕ) :
    ∀ L : List (ℕ × ℕ), L.Pairwise (fun a b ↦ Nat.Coprime a.snd b.snd) →
      (∀ x ∈ L, 0 < x.snd) →
      crtList rem L < (L.map Prod.snd).prod ∧
      ∀ x ∈ L, crtList rem L ≡ rem x.fst [MOD x.snd] := by
  intro L hpair hpos
  induction L with
  | nil => simp [crtList]
  | cons hd tl ih =>
    rcases hd with ⟨q, m⟩
    rw [List.pairwise_cons] at hpair
    have hpos_m : 0 < m := hpos (q, m) (by simp)
    have hpos_tl : ∀ x ∈ tl, 0 < x.snd := fun x hx ↦ hpos x (by simp [hx])
    obtain ⟨ih_lt, ih_mod⟩ := ih hpair.right hpos_tl
    have hcop : Nat.Coprime m (tl.map Prod.snd).prod := by
      refine Nat.coprime_list_prod_right_iff.mpr fun m' hm' ↦ ?_
      rw [List.mem_map] at hm'
      obtain ⟨y, hy, rfl⟩ := hm'
      exact hpair.left y hy
    have hprod_pos : 0 < (tl.map Prod.snd).prod := by
      have haux : ∀ l : List ℕ, (∀ m' ∈ l, 0 < m') → 0 < l.prod := by
        intro l hl
        induction l with
        | nil => simp
        | cons b bs ihb =>
          simp only [List.prod_cons]
          exact Nat.mul_pos (hl b (by simp)) (ihb fun m' hm' ↦ hl m' (by simp [hm']))
      refine haux (tl.map Prod.snd) fun m' hm' ↦ ?_
      rw [List.mem_map] at hm'
      obtain ⟨y, hy, rfl⟩ := hm'
      exact hpos_tl y hy
    dsimp only [crtList]
    split_ifs
    refine ⟨?_, ?_⟩
    · simp only [List.map_cons, List.prod_cons]
      exact Nat.chineseRemainder_lt_mul hcop (rem q) (crtList rem tl) hpos_m.ne' hprod_pos.ne'
    · intro x hx
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx_tl
      · exact (Nat.chineseRemainder hcop (rem q) (crtList rem tl)).property.left
      · have hdvd : x.snd ∣ (tl.map Prod.snd).prod :=
          List.dvd_prod (List.mem_map.mpr ⟨x, hx_tl, rfl⟩)
        have hcr := (Nat.chineseRemainder hcop (rem q) (crtList rem tl)).property.right
        exact (hcr.of_dvd hdvd).trans (ih_mod x hx_tl)

private lemma pairwise_coprime_prime_pows {L : List ℕ} (hnd : L.Nodup)
    (hprime : ∀ q ∈ L, q.Prime) (e : ℕ → ℕ) :
    (L.map fun q ↦ (q, q ^ e q)).Pairwise (fun a b ↦ Nat.Coprime a.snd b.snd) := by
  rw [List.pairwise_map, List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hpi : L[i].Prime := hprime L[i] (List.getElem_mem hi)
  have hpj : L[j].Prime := hprime L[j] (List.getElem_mem hj)
  have hne : L[i] ≠ L[j] := fun h ↦ absurd ((hnd.getElem_inj_iff).mp h) (by omega)
  exact ((Nat.coprime_primes hpi hpj).mpr hne).pow (e L[i]) (e L[j])

private lemma mem_find?_map_fst {α : Type*} (L : List ℕ) (hnd : L.Nodup)
    (f : ℕ → ℕ × α) (hf : ∀ q, (f q).fst = q) {q : ℕ} (hq : q ∈ L) :
    (L.map f).find? (fun t ↦ t.fst == q) = some (f q) := by
  induction L with
  | nil => simp at hq
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    rw [List.mem_cons] at hq
    simp only [List.map_cons, List.find?_cons, hf a]
    rcases hq with rfl | hq_tl
    · simp
    · have hne : (a == q) = false := beq_false_of_ne fun h ↦ hnd.left (h ▸ hq_tl)
      rw [hne]
      exact ih hnd.right hq_tl

/-- Step 2 + Step 3 of Maurer's reduction (`sec_reduction.tex:56–65`):
for each prime `q ∈ N.primeFactors`, run `hiddenPohligHellman` on the `q`-Sylow
subgroup to get `κ_{i,q}`; combine via CRT to get `k_i < n_i`; return
`E = ∑ i, k_i • B_i` and total comparison count. -/
noncomputable def maurerSylowCRT {p : ℕ} [Fact p.Prime] (σ : Genus2CurveData p)
    (D : σ.J) : σ.J × ℕ :=
  let N := σ.totalOrder
  let primes := N.primeFactors.toList
  let phResults : List (ℕ × (Fin 4 → ℕ) × ℕ) :=
    primes.map fun q ↦
      if hq : q.Prime then
        let Dq : qSylowSubgroup σ q :=
          ⟨sylowCofactor N q • D, sylowCofactor_nsmul_mem σ q D⟩
        let res := hiddenPohligHellman (qSylowBasis σ hq) Dq
        (q, res.fst, res.snd)
      else (q, fun _ ↦ 0, 0)
  let κLookup (i : Fin 4) (q : ℕ) : ℕ :=
    match phResults.find? (fun t ↦ t.fst == q) with
    | some t => t.snd.fst i
    | none => 0
  let k : Fin 4 → ℕ := fun i ↦
    crtList (κLookup i) (primes.map fun q ↦ (q, q ^ ((σ.orders i).factorization q)))
  let E : σ.J := ∑ i : Fin 4, k i • σ.basis i
  let totalComps : ℕ := (phResults.map fun t ↦ t.snd.snd).sum
  (E, totalComps)

private lemma sylowCofactors_gcd_one {N : ℕ} (hN : 1 < N) :
    N.primeFactors.gcd (fun q ↦ sylowCofactor N q) = 1 := by
  by_contra hne
  set g := N.primeFactors.gcd (fun q ↦ sylowCofactor N q)
  have hN_pos : 0 < N := by omega
  have hN1 : N ≠ 1 := by omega
  have hg_pos : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h0 | hpos
    · exfalso
      have h0_mem : ∀ q ∈ N.primeFactors, sylowCofactor N q = 0 :=
        fun q hq ↦ (Finset.gcd_eq_zero_iff.mp h0) q hq
      obtain ⟨q, hq⟩ := Nat.exists_prime_and_dvd hN1
      have hmem : q ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hq.left, hq.right, hN_pos.ne'⟩
      exact (sylowCofactor_pos hN_pos).ne' (h0_mem q hmem)
    · exact hpos
  obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd (show g ≠ 1 by omega)
  have hr_dvd_N : r ∣ N := by
    obtain ⟨q, hq⟩ := Nat.exists_prime_and_dvd hN1
    have hmem : q ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hq.1, hq.2, hN_pos.ne'⟩
    have hdvd_cof : r ∣ sylowCofactor N q := hr_dvd.trans (Finset.gcd_dvd hmem)
    exact hdvd_cof.trans ⟨q ^ (N.factorization q), sylowCofactor_mul_pow.symm⟩
  have hr_mem : r ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hr_prime, hr_dvd_N, hN_pos.ne'⟩
  have hr_dvd_cof : r ∣ sylowCofactor N r := hr_dvd.trans (Finset.gcd_dvd hr_mem)
  have hcop : Nat.Coprime (sylowCofactor N r) r := sylowCofactor_coprime hN_pos hr_prime
  exact hr_prime.not_dvd_one (hcop.symm.dvd_of_dvd_mul_left (dvd_mul_of_dvd_left hr_dvd_cof 1))

private lemma nsmul_eq_zero_of_sylow_annihilated {p : ℕ} [Fact p.Prime] (σ : Genus2CurveData p)
    (X : σ.J) (hX : ∀ q ∈ σ.totalOrder.primeFactors, sylowCofactor σ.totalOrder q • X = 0) :
    X = 0 := by
  set N := σ.totalOrder
  have hN_pos : 0 < N := σ.totalOrder_pos
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hN_pos) with hN1 | hN_gt1
  · have htot := totalOrder_nsmul_eq_zero σ X
    change N • X = 0 at htot
    rwa [← hN1, one_nsmul] at htot
  have hgcd := sylowCofactors_gcd_one hN_gt1
  have hlin : ∃ c : ℕ → ℤ, ∑ q ∈ N.primeFactors, c q * (sylowCofactor N q : ℤ) = 1 := by
    have : ∀ s : Finset ℕ, ∀ f : ℕ → ℕ,
        ∃ c : ℕ → ℤ, ∑ q ∈ s, c q * (f q : ℤ) = ((s.gcd f : ℕ) : ℤ) := by
      intro s f
      induction s using Finset.induction with
      | empty => exact ⟨fun _ ↦ 0, by simp⟩
      | @insert a s ha ih =>
        obtain ⟨c, hc⟩ := ih
        rw [Finset.gcd_insert]
        set g := s.gcd f
        have hbez : (f a : ℤ) * Nat.gcdA (f a) g + (g : ℤ) * Nat.gcdB (f a) g =
            (Nat.gcd (f a) g : ℤ) := by
          exact_mod_cast (Nat.gcd_eq_gcd_ab (f a) g).symm
        refine ⟨fun q ↦ if q = a then Nat.gcdA (f a) g else Nat.gcdB (f a) g * c q, ?_⟩
        rw [Finset.sum_insert ha]
        simp only [↓reduceIte]
        have hsum : ∑ q ∈ s, (if q = a then Nat.gcdA (f a) g else Nat.gcdB (f a) g * c q) *
              (f q : ℤ) = Nat.gcdB (f a) g * ∑ q ∈ s, c q * (f q : ℤ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          have hne : q ≠ a := fun h ↦ ha (h ▸ hq)
          simp only [hne, ↓reduceIte]
          ring
        rw [hsum, hc]
        change Nat.gcdA (f a) g * (f a : ℤ) + Nat.gcdB (f a) g * (g : ℤ) =
          (Nat.gcd (f a) g : ℤ)
        rw [← hbez]
        ring
    obtain ⟨c, hc⟩ := this N.primeFactors (sylowCofactor N)
    rw [hgcd] at hc
    exact ⟨c, by simpa using hc⟩
  obtain ⟨c, hc⟩ := hlin
  calc X = (1 : ℤ) • X := (one_zsmul X).symm
    _ = (∑ q ∈ N.primeFactors, c q * (sylowCofactor N q : ℤ)) • X := by rw [hc]
    _ = ∑ q ∈ N.primeFactors, (c q * (sylowCofactor N q : ℤ)) • X := by rw [Finset.sum_smul]
    _ = 0 := Finset.sum_eq_zero fun q hq ↦ by
        rw [mul_zsmul, natCast_zsmul, hX q hq, zsmul_zero]

/-- **Correctness of Steps 2–3 (`sec_reduction.tex:56–65`)**:
`maurerSylowCRT σ D` returns `E = D` and its comparison count is at most
`∑_{q ∈ N.primeFactors} (max_i v_q(n_i)) * q^4`. -/
theorem maurerSylowCRT_spec {p : ℕ} [Fact p.Prime] (σ : Genus2CurveData p) (D : σ.J) :
    (maurerSylowCRT σ D).fst = D ∧
    (maurerSylowCRT σ D).snd ≤
      ∑ q ∈ σ.totalOrder.primeFactors,
        maxExp (fun i ↦ (σ.orders i).factorization q) * q ^ 4 := by
  set N := σ.totalOrder
  set primes := N.primeFactors.toList
  let mkRes : ℕ → ℕ × (Fin 4 → ℕ) × ℕ := fun q ↦
    if hq : q.Prime then
      let Dq : qSylowSubgroup σ q :=
        ⟨sylowCofactor N q • D, sylowCofactor_nsmul_mem σ q D⟩
      let res := hiddenPohligHellman (qSylowBasis σ hq) Dq
      (q, res.fst, res.snd)
    else (q, fun _ ↦ 0, 0)
  have hmkRes_fst : ∀ q, (mkRes q).fst = q := fun q ↦ by
    dsimp only [mkRes]; split_ifs <;> rfl
  let phResults := primes.map mkRes
  let κLookup (i : Fin 4) (q : ℕ) : ℕ :=
    match phResults.find? (fun t ↦ t.fst == q) with
    | some t => t.snd.fst i
    | none => 0
  let k : Fin 4 → ℕ := fun i ↦
    crtList (κLookup i) (primes.map fun q ↦ (q, q ^ ((σ.orders i).factorization q)))
  have hnodup : primes.Nodup := Finset.nodup_toList N.primeFactors
  have hmem_primes : ∀ q, q ∈ primes ↔ q ∈ N.primeFactors := fun q ↦ Finset.mem_toList
  have hprime_primes : ∀ q ∈ primes, q.Prime :=
    fun q hq ↦ (Nat.mem_primeFactors.mp ((hmem_primes q).mp hq)).left
  have hcrt : ∀ i q, q ∈ N.primeFactors →
      k i ≡ κLookup i q [MOD q ^ ((σ.orders i).factorization q)] := by
    intro i q hq_mem
    have hq_p : q ∈ primes := (hmem_primes q).mpr hq_mem
    set L := primes.map fun r ↦ (r, r ^ ((σ.orders i).factorization r))
    have hpair := pairwise_coprime_prime_pows hnodup hprime_primes
      (fun r ↦ (σ.orders i).factorization r)
    have hpos : ∀ x ∈ L, 0 < x.snd := by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      exact pow_pos (hprime_primes r hr).pos _
    have hspec := crtList_spec (κLookup i) L hpair hpos
    exact hspec.right (q, q ^ ((σ.orders i).factorization q))
      (List.mem_map.mpr ⟨q, hq_p, rfl⟩)
  have hE_eq : ∑ i : Fin 4, k i • σ.basis i = D := by
    apply sub_eq_zero.mp
    apply nsmul_eq_zero_of_sylow_annihilated σ
    intro q hq_mem
    have hq_prime : q.Prime := (Nat.mem_primeFactors.mp hq_mem).left
    have hq_p : q ∈ primes := (hmem_primes q).mpr hq_mem
    have hfind := mem_find?_map_fst primes hnodup mkRes hmkRes_fst hq_p
    have hκ_eq : ∀ i : Fin 4, κLookup i q =
        (hiddenPohligHellman (qSylowBasis σ hq_prime)
          ⟨sylowCofactor N q • D, sylowCofactor_nsmul_mem σ q D⟩).fst i := by
      intro i
      dsimp only [κLookup, phResults]
      rw [hfind]
      simp [mkRes, hq_prime]
    have hph := lem_ph (qSylowBasis σ hq_prime)
      ⟨sylowCofactor N q • D, sylowCofactor_nsmul_mem σ q D⟩
    have hph_eq := congrArg (qSylowSubgroup σ q).subtype hph.right.left
    rw [map_sum] at hph_eq
    simp only [map_nsmul] at hph_eq
    change sylowCofactor N q • D = ∑ i : Fin 4,
      (hiddenPohligHellman (qSylowBasis σ hq_prime) _).fst i •
        (sylowCofactor N q • σ.basis i) at hph_eq
    rw [smul_sub, sub_eq_zero, Finset.smul_sum, hph_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_comm, ← hκ_eq i]
    have hmod_i : k i ≡ κLookup i q [MOD q ^ ((σ.orders i).factorization q)] :=
      hcrt i q hq_mem
    have hord_Ci : (q ^ ((σ.orders i).factorization q)) •
        (sylowCofactor N q • σ.basis i) = 0 := by
      have hsub : (q ^ ((σ.orders i).factorization q)) •
          (⟨sylowCofactor N q • σ.basis i,
            sylowCofactor_nsmul_mem σ q (σ.basis i)⟩ : qSylowSubgroup σ q) = 0 := by
        rw [← qSylow_basis_order σ hq_prime i, addOrderOf_nsmul_eq_zero]
      exact congrArg Subtype.val hsub
    have hmod_smul : ∀ a : ℕ, a • (sylowCofactor N q • σ.basis i) =
        (a % q ^ ((σ.orders i).factorization q)) • (sylowCofactor N q • σ.basis i) := by
      intro a
      conv_lhs =>
        rw [← Nat.div_add_mod a (q ^ ((σ.orders i).factorization q)), add_nsmul,
          mul_nsmul', smul_comm, hord_Ci, smul_zero, zero_add]
    rw [hmod_smul (k i), hmod_smul (κLookup i q), hmod_i]
  refine ⟨?_, ?_⟩
  · dsimp only [maurerSylowCRT]
    exact hE_eq
  · change (phResults.map fun t ↦ t.snd.snd).sum ≤ _
    have hsum_eq : (phResults.map fun t ↦ t.snd.snd).sum =
        ∑ q ∈ N.primeFactors, (mkRes q).snd.snd := by
      dsimp only [phResults, primes]
      rw [List.map_map, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    rw [hsum_eq]
    refine Finset.sum_le_sum fun q hq_mem ↦ ?_
    have hq_prime : q.Prime := (Nat.mem_primeFactors.mp hq_mem).left
    have hph := lem_ph (qSylowBasis σ hq_prime)
      ⟨sylowCofactor N q • D, sylowCofactor_nsmul_mem σ q D⟩
    simp only [mkRes, hq_prime, ↓reduceDIte]
    exact hph.right.right

private lemma encodeMumford_toMumford_inj {p : ℕ} [Fact p.Prime] {Enc : Type*}
    (bbf : BlackBoxField p Enc) (σ : Genus2CurveData p) :
    Function.Injective (fun x : σ.J ↦ encodeMumford bbf (σ.toMumford x)) :=
  (encodeMumford_injective bbf).comp σ.toMumford.injective

/-- Sum of 4 encoded Mumford divisors via `bbfCantorAdd`. -/
def bbfCantorSum4 {p : ℕ} [Fact p.Prime] {Enc : Type*} [DecidableEq Enc]
    (bbf : BlackBoxField p Enc) (f_enc : List Enc)
    (v : Fin 4 → EncodedMumford Enc) : EncodedMumford Enc :=
  bbfCantorAdd bbf f_enc (bbfCantorAdd bbf f_enc (bbfCantorAdd bbf f_enc (v 0) (v 1)) (v 2)) (v 3)

private lemma bbfCantorSum4_spec {p : ℕ} [Fact p.Prime] {Enc : Type*} [DecidableEq Enc]
    (bbf : BlackBoxField p Enc) (σ : Genus2CurveData p) (x : Fin 4 → σ.J) :
    bbfCantorSum4 bbf (encodePoly bbf σ.f) (fun i ↦ encodeMumford bbf (σ.toMumford (x i))) =
      encodeMumford bbf (σ.toMumford (∑ i : Fin 4, x i)) := by
  simp only [bbfCantorSum4, bbfCantorAdd_spec bbf σ.f σ.f_deg, ← σ.toMumford_add,
    Fin.sum_univ_four, add_assoc]

/-- Encoded single digit-recovery step at level `j` in `EncodedMumford Enc`. -/
noncomputable def bbfPhFindDigits {p : ℕ} [Fact p.Prime] {Enc : Type*} [DecidableEq Enc]
    (bbf : BlackBoxField p Enc) (f_enc : List Enc) (q : ℕ) (e : Fin 4 → ℕ)
    (qBasis : Fin 4 → EncodedMumford Enc) (j : ℕ) (Δ_enc : EncodedMumford Enc) :
    (Fin 4 → ℕ) × ℕ :=
  let candidates : List (Fin 4 → Fin q) :=
    (Fintype.elems : Finset (Fin 4 → Fin q)).toList.filter
      (fun c ↦ ∀ i : Fin 4, e i ≤ j → (c i : ℕ) = 0)
  let matchPred (c : Fin 4 → Fin q) : Bool :=
    decide (Δ_enc = bbfCantorSum4 bbf f_enc
      (fun i ↦ bbfCantorSMul bbf f_enc ((c i : ℕ) * q ^ (e i - 1)) (qBasis i)))
  match candidates.find? (fun c ↦ matchPred c) with
  | some c => (fun i ↦ (c i : ℕ), candidates.length)
  | none => (fun _ ↦ 0, candidates.length)

private lemma bbfPhFindDigits_eq {p : ℕ} [Fact p.Prime] {Enc : Type*} [DecidableEq Enc]
    (bbf : BlackBoxField p Enc) (σ : Genus2CurveData p) {q : ℕ} (hq : q.Prime)
    (j : ℕ) (Δ : qSylowSubgroup σ q) :
    bbfPhFindDigits bbf (encodePoly bbf σ.f) q (fun i ↦ (σ.orders i).factorization q)
      (fun i ↦ encodeMumford bbf (σ.toMumford ((qSylowBasis σ hq).basis i : σ.J))) j
      (encodeMumford bbf (σ.toMumford (Δ : σ.J))) =
      phFindDigits (qSylowBasis σ hq) j Δ := by
  let B := qSylowBasis σ hq
  let encJ : σ.J → EncodedMumford Enc := fun x ↦ encodeMumford bbf (σ.toMumford x)
  have henc_inj : Function.Injective encJ := encodeMumford_toMumford_inj bbf σ
  have hpred : ∀ c : Fin 4 → Fin q,
      decide (encJ (Δ : σ.J) = bbfCantorSum4 bbf (encodePoly bbf σ.f)
        (fun i ↦ bbfCantorSMul bbf (encodePoly bbf σ.f)
          ((c i : ℕ) * q ^ ((σ.orders i).factorization q - 1))
          (encJ ((B.basis i : qSylowSubgroup σ q) : σ.J)))) =
      decide (Δ = ∑ i : Fin 4, (c i : ℕ) •
        ((q ^ ((σ.orders i).factorization q - 1)) • B.basis i)) := by
    intro c
    have hrhs : bbfCantorSum4 bbf (encodePoly bbf σ.f)
        (fun i ↦ bbfCantorSMul bbf (encodePoly bbf σ.f)
          ((c i : ℕ) * q ^ ((σ.orders i).factorization q - 1))
          (encJ ((B.basis i : qSylowSubgroup σ q) : σ.J))) =
        encJ ((∑ i : Fin 4, (c i : ℕ) •
          ((q ^ ((σ.orders i).factorization q - 1)) • B.basis i) : qSylowSubgroup σ q) : σ.J) := by
      have hsmul : ∀ i : Fin 4,
          bbfCantorSMul bbf (encodePoly bbf σ.f)
            ((c i : ℕ) * q ^ ((σ.orders i).factorization q - 1))
            (encJ ((B.basis i : qSylowSubgroup σ q) : σ.J)) =
          encJ (((c i : ℕ) • ((q ^ ((σ.orders i).factorization q - 1)) • B.basis i) :
            qSylowSubgroup σ q) : σ.J) := by
        intro i
        rw [bbfCantorSMul_spec bbf σ.f_deg σ.toMumford σ.toMumford_zero σ.toMumford_add]
        congr 2
        rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_nsmul, ← mul_nsmul']
      simp_rw [hsmul]
      rw [bbfCantorSum4_spec bbf σ]
      push_cast
      rfl
    rw [hrhs]
    exact Bool.eq_iff_iff.mpr (by
      simp only [decide_eq_true_eq]
      exact henc_inj.eq_iff.trans SetLike.coe_eq_coe)
  simp only [bbfPhFindDigits, phFindDigits]
  simp only [B, encJ] at hpred
  simp_rw [hpred]
  split <;> rename_i h1 <;> split <;> rename_i h2
  · have heq : some _ = some _ := h1.symm.trans (by convert h2)
    cases heq
    rfl
  · exfalso
    have : some _ = none := h1.symm.trans (by convert h2)
    cases this
  · exfalso
    have : none = some _ := h1.symm.trans (by convert h2)
    cases this
  · rfl

/-- Recursive downward Pohlig–Hellman loop in `EncodedMumford Enc`. -/
noncomputable def bbfPhDown {p : ℕ} [Fact p.Prime] {Enc : Type*} [DecidableEq Enc]
    (bbf : BlackBoxField p Enc) (f_enc : List Enc) (q : ℕ) (e : Fin 4 → ℕ)
    (qBasis : Fin 4 → EncodedMumford Enc) (R_enc : EncodedMumford Enc) (fMax : ℕ) :
    ℕ → (Fin 4 → ℕ) × ℕ
  | 0 => (fun _ ↦ 0, 0)
  | k + 1 =>
    let prev := bbfPhDown bbf f_enc q e qBasis R_enc fMax k
    let j := fMax - (k + 1)
    let Rj := bbfCantorSMul bbf f_enc (q ^ j) R_enc
    let sumTerm := bbfCantorSum4 bbf f_enc
      (fun i ↦ bbfCantorSMul bbf f_enc (prev.fst i * q ^ j) (qBasis i))
    let Δ_enc := bbfCantorAdd bbf f_enc Rj (bbfCantorNeg bbf sumTerm)
    let res := bbfPhFindDigits bbf f_enc q e qBasis j Δ_enc
    let κ' := fun i : Fin 4 ↦
      if j < e i then prev.fst i + res.fst i * q ^ (e i - 1 - j) else 0
    (κ', prev.snd + res.snd)

private lemma bbfPhDown_eq {p : ℕ} [Fact p.Prime] {Enc : Type*} [DecidableEq Enc]
    (bbf : BlackBoxField p Enc) (σ : Genus2CurveData p) {q : ℕ} (hq : q.Prime)
    (R : qSylowSubgroup σ q) (fMax k : ℕ) :
    bbfPhDown bbf (encodePoly bbf σ.f) q (fun i ↦ (σ.orders i).factorization q)
      (fun i ↦ encodeMumford bbf (σ.toMumford ((qSylowBasis σ hq).basis i : σ.J)))
      (encodeMumford bbf (σ.toMumford (R : σ.J))) fMax k =
      phDown (qSylowBasis σ hq) R fMax k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [bbfPhDown, phDown, ih]
    set B := qSylowBasis σ hq
    set prev := phDown B R fMax k
    set j := fMax - (k + 1)
    have hΔ : bbfCantorAdd bbf (encodePoly bbf σ.f)
        (bbfCantorSMul bbf (encodePoly bbf σ.f) (q ^ j)
          (encodeMumford bbf (σ.toMumford (R : σ.J))))
        (bbfCantorNeg bbf (bbfCantorSum4 bbf (encodePoly bbf σ.f)
          (fun i ↦ bbfCantorSMul bbf (encodePoly bbf σ.f) (prev.fst i * q ^ j)
            (encodeMumford bbf (σ.toMumford ((B.basis i : qSylowSubgroup σ q) : σ.J)))))) =
        encodeMumford bbf (σ.toMumford (((q ^ j) • R -
          ∑ i : Fin 4, prev.fst i • ((q ^ j) • B.basis i) : qSylowSubgroup σ q) : σ.J)) := by
      have hRj : bbfCantorSMul bbf (encodePoly bbf σ.f) (q ^ j)
          (encodeMumford bbf (σ.toMumford (R : σ.J))) =
          encodeMumford bbf (σ.toMumford (((q ^ j) • R : qSylowSubgroup σ q) : σ.J)) := by
        rw [bbfCantorSMul_spec bbf σ.f_deg σ.toMumford σ.toMumford_zero σ.toMumford_add]
        rfl
      have hterm : ∀ i : Fin 4,
          bbfCantorSMul bbf (encodePoly bbf σ.f) (prev.fst i * q ^ j)
            (encodeMumford bbf (σ.toMumford ((B.basis i : qSylowSubgroup σ q) : σ.J))) =
          encodeMumford bbf (σ.toMumford
            ((prev.fst i • ((q ^ j) • B.basis i) : qSylowSubgroup σ q) : σ.J)) := by
        intro i
        rw [bbfCantorSMul_spec bbf σ.f_deg σ.toMumford σ.toMumford_zero σ.toMumford_add]
        congr 2
        rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_nsmul, ← mul_nsmul']
      simp_rw [hterm]
      rw [bbfCantorSum4_spec bbf σ, bbfCantorNeg_spec bbf σ.f, ← σ.toMumford_neg,
        hRj, bbfCantorAdd_spec bbf σ.f σ.f_deg, ← σ.toMumford_add]
      congr 2
      simp only [sub_eq_add_neg, AddSubgroup.coe_add, AddSubgroup.coe_neg]
      push_cast
      rfl
    rw [hΔ, bbfPhFindDigits_eq]

/-- Digit-by-digit Pohlig–Hellman in `EncodedMumford Enc`. -/
noncomputable def bbfHiddenPohligHellman {p : ℕ} [Fact p.Prime] {Enc : Type*} [DecidableEq Enc]
    (bbf : BlackBoxField p Enc) (f_enc : List Enc) (q : ℕ) (e : Fin 4 → ℕ)
    (qBasis : Fin 4 → EncodedMumford Enc) (R_enc : EncodedMumford Enc) :
    (Fin 4 → ℕ) × ℕ :=
  bbfPhDown bbf f_enc q e qBasis R_enc (maxExp e) (maxExp e)

/-- Steps 2–3 of Maurer's reduction executed entirely in `EncodedMumford Enc`,
returning `(k, totalComps)` where `k : Fin 4 → ℕ` are the CRT coefficients. -/
noncomputable def bbfMaurerSylowCRT {p : ℕ} [Fact p.Prime] {Enc : Type*} [DecidableEq Enc]
    (bbf : BlackBoxField p Enc) (σ : Genus2CurveData p)
    (D_enc : EncodedMumford Enc) : (Fin 4 → ℕ) × ℕ :=
  let N := σ.totalOrder
  let primes := N.primeFactors.toList
  let f_enc := encodePoly bbf σ.f
  let B_enc : Fin 4 → EncodedMumford Enc :=
    fun i ↦ encodeMumford bbf (σ.toMumford (σ.basis i))
  let phResults : List (ℕ × (Fin 4 → ℕ) × ℕ) :=
    primes.map fun q ↦
      let cof := sylowCofactor N q
      let Dq_enc := bbfCantorSMul bbf f_enc cof D_enc
      let qBasis := fun i : Fin 4 ↦ bbfCantorSMul bbf f_enc cof (B_enc i)
      let res := bbfHiddenPohligHellman bbf f_enc q
        (fun i ↦ (σ.orders i).factorization q) qBasis Dq_enc
      (q, res.fst, res.snd)
  let κLookup (i : Fin 4) (q : ℕ) : ℕ :=
    match phResults.find? (fun t ↦ t.fst == q) with
    | some t => t.snd.fst i
    | none => 0
  let k : Fin 4 → ℕ := fun i ↦
    crtList (κLookup i) (primes.map fun q ↦ (q, q ^ ((σ.orders i).factorization q)))
  let totalComps : ℕ := (phResults.map fun t ↦ t.snd.snd).sum
  (k, totalComps)

private lemma bbfMaurerSylowCRT_eq {p : ℕ} [Fact p.Prime] {Enc : Type*} [DecidableEq Enc]
    (bbf : BlackBoxField p Enc) (σ : Genus2CurveData p) (D : σ.J) :
    let res := bbfMaurerSylowCRT bbf σ (encodeMumford bbf (σ.toMumford D))
    ∑ i : Fin 4, res.fst i • σ.basis i = (maurerSylowCRT σ D).fst ∧
    res.snd = (maurerSylowCRT σ D).snd := by
  dsimp only [bbfMaurerSylowCRT, maurerSylowCRT]
  set N := σ.totalOrder
  set primes := N.primeFactors.toList
  have hph_eq : ∀ q ∈ primes,
      (let cof := sylowCofactor N q
       let Dq_enc := bbfCantorSMul bbf (encodePoly bbf σ.f) cof
         (encodeMumford bbf (σ.toMumford D))
       let qBasis := fun i : Fin 4 ↦ bbfCantorSMul bbf (encodePoly bbf σ.f) cof
         (encodeMumford bbf (σ.toMumford (σ.basis i)))
       let res := bbfHiddenPohligHellman bbf (encodePoly bbf σ.f) q
         (fun i ↦ (σ.orders i).factorization q) qBasis Dq_enc
       (q, res.fst, res.snd)) =
      (if hq : q.Prime then
        let Dq : qSylowSubgroup σ q :=
          ⟨sylowCofactor N q • D, sylowCofactor_nsmul_mem σ q D⟩
        let res := hiddenPohligHellman (qSylowBasis σ hq) Dq
        (q, res.fst, res.snd)
       else (q, fun _ ↦ 0, 0)) := by
    intro q hq_mem
    have hq : q.Prime := (Nat.mem_primeFactors.mp (Finset.mem_toList.mp hq_mem)).left
    simp only [hq, ↓reduceDIte]
    have hDq : bbfCantorSMul bbf (encodePoly bbf σ.f) (sylowCofactor N q)
        (encodeMumford bbf (σ.toMumford D)) =
        encodeMumford bbf (σ.toMumford ((⟨sylowCofactor N q • D,
          sylowCofactor_nsmul_mem σ q D⟩ : qSylowSubgroup σ q) : σ.J)) := by
      rw [bbfCantorSMul_spec bbf σ.f_deg σ.toMumford σ.toMumford_zero σ.toMumford_add]
    have hBq : (fun i : Fin 4 ↦ bbfCantorSMul bbf (encodePoly bbf σ.f) (sylowCofactor N q)
        (encodeMumford bbf (σ.toMumford (σ.basis i)))) =
        (fun i : Fin 4 ↦ encodeMumford bbf (σ.toMumford
          (((qSylowBasis σ hq).basis i : qSylowSubgroup σ q) : σ.J))) := by
      ext1 i
      rw [bbfCantorSMul_spec bbf σ.f_deg σ.toMumford σ.toMumford_zero σ.toMumford_add]
      rfl
    dsimp only [bbfHiddenPohligHellman, hiddenPohligHellman]
    rw [hDq, hBq, bbfPhDown_eq]
  have hlist : primes.map (fun q ↦
      let cof := sylowCofactor N q
      let Dq_enc := bbfCantorSMul bbf (encodePoly bbf σ.f) cof
        (encodeMumford bbf (σ.toMumford D))
      let qBasis := fun i : Fin 4 ↦ bbfCantorSMul bbf (encodePoly bbf σ.f) cof
        (encodeMumford bbf (σ.toMumford (σ.basis i)))
      let res := bbfHiddenPohligHellman bbf (encodePoly bbf σ.f) q
        (fun i ↦ (σ.orders i).factorization q) qBasis Dq_enc
      (q, res.fst, res.snd)) =
      primes.map (fun q ↦
        if hq : q.Prime then
          let Dq : qSylowSubgroup σ q :=
            ⟨sylowCofactor N q • D, sylowCofactor_nsmul_mem σ q D⟩
          let res := hiddenPohligHellman (qSylowBasis σ hq) Dq
          (q, res.fst, res.snd)
        else (q, fun _ ↦ 0, 0)) :=
    List.map_congr_left hph_eq
  rw [hlist]
  exact ⟨rfl, rfl⟩

/-- Full black-box Maurer extraction (`sec_reduction.tex:30–65`):
takes `bbf : BlackBoxField p Enc`, advice `σ`, encoded challenge `target`
(`= bbf.encode a`), and shift `r : ZMod p` (without `a` or `b` in the clear!):
1. Computes `enc(a + r) = bbf.addOp target (bbfEncodeZMod bbf r)` and
   `enc(f(a + r)) = bbfEvalPoly bbf (encodePoly bbf σ.f) enc(a + r)`.
2. Takes the square root `enc(b) = bbfSqrt bbf σ.ξ enc(f(a + r))` via Tonelli–Shanks.
3. Forms the encoded Mumford divisor `D_enc = (X - enc(a + r), enc(b))`.
4. Runs `bbfMaurerSylowCRT` in `EncodedMumford Enc` to obtain `k : Fin 4 → ℕ`.
5. Computes `E = ∑ i, k i • B_i` in `σ.J` and reads off `-(toMumford E).u.coeff 0 - r`. -/
noncomputable def maurerExtractBBF {p : ℕ} [Fact p.Prime] {Enc : Type*} [DecidableEq Enc]
    (bbf : BlackBoxField p Enc) (σ : Genus2CurveData p)
    (target : Enc) (r : ZMod p) : ZMod p × ℕ :=
  let enc_a' := bbf.addOp target (bbfEncodeZMod bbf r)
  let enc_fa' := bbfEvalPoly bbf (encodePoly bbf σ.f) enc_a'
  let enc_b := bbfSqrt bbf σ.ξ enc_fa'
  let D_enc := bbfAffineMumford bbf enc_a' enc_b
  let res := bbfMaurerSylowCRT bbf σ D_enc
  let E := ∑ i : Fin 4, res.fst i • σ.basis i
  (-(σ.toMumford E).u.coeff 0 - r, res.snd)

/-- Maurer extraction instantiated with the Diffie–Hellman black-box field
`dhBlackBoxField g p hg oracle`, receiving only `(oracle, σ, target, r)`. -/
noncomputable def maurerExtractDH {G : Type*} [Group G] [DecidableEq G]
    (g : G) (p : ℕ) [Fact p.Prime] (hg : orderOf g = p)
    (oracle : DiffieHellmanOracle G g p) (σ : Genus2CurveData p)
    (target : G) (r : ZMod p) : ZMod p × ℕ :=
  maurerExtractBBF (dhBlackBoxField g p hg oracle) σ target r

/-- **Theorem 1 (BBF form, `thm:main`, `main.tex:103–108`)**:
Given any `bbf : BlackBoxField p Enc`, advice `σ : Genus2CurveData p`,
encoded challenge `target = bbf.encode a`, and shift `r : ZMod p` such that
`IsSquare (σ.f.eval (a + r))`, `maurerExtractBBF bbf σ target r` recovers `a`
with comparison count at most `∑_{q ∈ N.primeFactors} maxExp (v_q(n_i)) * q^4`. -/
theorem thm_main_bbf {p : ℕ} [Fact p.Prime] {Enc : Type*} [DecidableEq Enc]
    (bbf : BlackBoxField p Enc) (σ : Genus2CurveData p)
    (target : Enc) (r a : ZMod p) (htarget : target = bbf.encode a)
    (hsq : IsSquare (σ.f.eval (a + r))) :
    let res := maurerExtractBBF bbf σ target r
    res.fst = a ∧
    res.snd ≤ ∑ q ∈ σ.totalOrder.primeFactors,
      maxExp (fun i ↦ (σ.orders i).factorization q) * q ^ 4 := by
  have henc_a' : bbf.addOp target (bbfEncodeZMod bbf r) = bbf.encode (a + r) := by
    rw [htarget, bbfEncodeZMod_spec, bbf.add_spec]
  have henc_fa' : bbfEvalPoly bbf (encodePoly bbf σ.f)
      (bbf.addOp target (bbfEncodeZMod bbf r)) = bbf.encode (σ.f.eval (a + r)) := by
    rw [henc_a', bbfEvalPoly_spec]
  have hp2 : p ≠ 2 := by
    intro hp2
    subst hp2
    apply σ.ξ_nonsquare
    have hval : σ.ξ.val = 0 ∨ σ.ξ.val = 1 := by
      have := ZMod.val_lt σ.ξ
      omega
    rcases hval with h0 | h1
    · exact ⟨0, by rw [← ZMod.natCast_zmod_val σ.ξ, h0]; norm_num⟩
    · exact ⟨1, by rw [← ZMod.natCast_zmod_val σ.ξ, h1]; norm_num⟩
  obtain ⟨b, hsqrt, hb⟩ := bbfSqrt_spec bbf hp2 σ.ξ σ.ξ_nonsquare (σ.f.eval (a + r)) hsq
  let D : σ.J := σ.toMumford.symm (affineMumford σ.f (a + r) b hb)
  have hD_enc : bbfAffineMumford bbf (bbf.addOp target (bbfEncodeZMod bbf r))
      (bbfSqrt bbf σ.ξ (bbfEvalPoly bbf (encodePoly bbf σ.f)
        (bbf.addOp target (bbfEncodeZMod bbf r)))) =
      encodeMumford bbf (σ.toMumford D) := by
    rw [henc_a', bbfEvalPoly_spec, hsqrt, bbfAffineMumford_spec bbf σ.f (a + r) b hb]
    simp [D]
  obtain ⟨hE, hcomp⟩ := maurerSylowCRT_spec σ D
  obtain ⟨hcrt_E, hcrt_snd⟩ := bbfMaurerSylowCRT_eq bbf σ D
  refine ⟨?_, ?_⟩
  · dsimp only [maurerExtractBBF]
    rw [hD_enc, hcrt_E, hE]
    simp only [D, Equiv.apply_symm_apply, affineMumford_u]
    simp [Polynomial.coeff_X, Polynomial.coeff_C]
  · dsimp only [maurerExtractBBF]
    rw [hD_enc, hcrt_snd]
    exact hcomp

/-- **Theorem 1 (`thm:main`, `main.tex:103–108`)**:
Given prime `p`, advice `σ : Genus2CurveData p`, cyclic group `G = ⟨g⟩` of order `p`
with a Diffie–Hellman oracle, challenge `target = g ^ a.val`, and any shift `r : ZMod p`
such that `IsSquare (σ.f.eval (a + r))`:
1. The advice bit budget satisfies `adviceBitBudget (bitLen p) = 30 * bitLen p + 12`.
2. `maurerExtractDH g p hg oracle σ target r` (which receives only `oracle`, `σ`, `target`, `r`)
   recovers `a` exactly.
3. The Sylow Pohlig–Hellman comparison count is at most
   `∑_{q ∈ N.primeFactors} maxExp (v_q(n_i)) * q^4`.
4. When `150 ≤ p`, at least `p / 3` shifts `r' ∈ 𝔽_p` make `f(a + r')` a square. -/
theorem thm_main {G : Type*} [Group G] [DecidableEq G] (g : G) (p : ℕ) [hp : Fact p.Prime]
    (hg : orderOf g = p) (oracle : DiffieHellmanOracle G g p)
    (σ : Genus2CurveData p) (target : G) (r a : ZMod p)
    (htarget : target = g ^ a.val) (hsq : IsSquare (σ.f.eval (a + r))) :
    let res := maurerExtractDH g p hg oracle σ target r
    adviceBitBudget (bitLen p) = 30 * bitLen p + 12 ∧
    res.fst = a ∧
    res.snd ≤ ∑ q ∈ σ.totalOrder.primeFactors,
      maxExp (fun i ↦ (σ.orders i).factorization q) * q ^ 4 ∧
    (150 ≤ p → p ≤ 3 * (Finset.univ.filter fun r' : ZMod p ↦
      IsSquare (σ.f.eval (a + r'))).card) ∧
    (∃ bbf : BlackBoxField p G, ∀ x : ZMod p, bbf.encode x = g ^ x.val) := by
  have hbbf_res := thm_main_bbf (dhBlackBoxField g p hg oracle) σ target r a
    (htarget.trans (dhBlackBoxField_encode g p hg oracle a).symm) hsq
  refine ⟨adviceBitBudget_eq (bitLen p), hbbf_res.1, hbbf_res.2, ?_,
    ⟨dhBlackBoxField g p hg oracle, dhBlackBoxField_encode g p hg oracle⟩⟩
  intro hp150
  have hbij : (Finset.univ.filter fun r' : ZMod p ↦ IsSquare (σ.f.eval (a + r'))).card =
      (Finset.univ.filter fun u : ZMod p ↦ IsSquare (σ.f.eval u)).card := by
    refine Finset.card_bij (fun r' _ ↦ a + r') (fun r' hr' ↦ ?_)
      (fun r₁ _ r₂ _ h ↦ add_left_cancel h) (fun u hu ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr' ⊢
      exact hr'
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact ⟨u - a, by simpa [sub_eq_add_neg, add_assoc] using hu, by ring⟩
  rw [hbij]
  exact σ.weil_density hp150

end

end Papers.arxiv_2611_22290
