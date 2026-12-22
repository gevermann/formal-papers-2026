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

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries for *Non-Trivial Zero-Knowledge Implies One-Way Functions*

Formalizes Section 2 of Chakraborty, Hulett, Khurana, and Tomer (`arXiv:2602.17651v1`):
- Negligible, noticeable, and `NoticeablyLt` (`a <_n b`) asymptotic relations
- Finite probability distributions (`FinDist`), monadic composition (`pure`, `map`, `bind`, `iid`),
  statistical distance (`statDist`), data-processing inequality, and expectation-difference bounds
- Multiplicative and additive Chernoff bounds (`chernoff_mult_above`, `chernoff_mult_below`,
  `chernoff_add`) for i.i.d. Bernoulli trials
- Computational model (`CompModel`) and genuine definitions of `InIoBPPpoly`, `InIoPpoly`,
  `IoUE`, `AiOWFExists`, `OWFExists`, and `[LMP]` decision-to-inversion reductions.
-/

public section

namespace Papers.arxiv_2602_17651

open scoped BigOperators

/-! ### Asymptotic Predicates (Section 2.1) -/

/-- A function `p : ℕ → ℝ` is polynomially bounded if `∃ C d, ∀ n, p n ≤ C * (n + 1) ^ d`. -/
@[expose] def PolyBounded (p : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ, ∀ n : ℕ, p n ≤ C * ((n : ℝ) + 1) ^ d

/-- A function `μ : ℕ → ℝ` is negligible if for every positive polynomial `p`, `μ n < 1 / p n`
for all sufficiently large `n`. -/
@[expose] def Negligible (μ : ℕ → ℝ) : Prop :=
  ∀ p : ℕ → ℝ, PolyBounded p → (∀ n, 0 < p n) →
    ∃ n₀ : ℕ, ∀ n ≥ n₀, μ n < 1 / p n

/-- A function `μ : ℕ → ℝ` is noticeable if there exists a positive polynomial `p` such that
`1 / p n ≤ μ n` for all sufficiently large `n`. -/
@[expose] def Noticeable (μ : ℕ → ℝ) : Prop :=
  ∃ p : ℕ → ℝ, PolyBounded p ∧ (∀ n, 0 < p n) ∧
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 1 / p n ≤ μ n

/-- `a <_n b` (`NoticeablyLt a b`): `b - a` is noticeable, i.e. there exists a positive
polynomial `p` such that `a n < b n - 1 / p n` for all sufficiently large `n`. -/
@[expose] def NoticeablyLt (a b : ℕ → ℝ) : Prop :=
  ∃ p : ℕ → ℝ, PolyBounded p ∧ (∀ n, 0 < p n) ∧
    ∃ n₀ : ℕ, ∀ n ≥ n₀, a n < b n - 1 / p n

lemma PolyBounded.const {c : ℝ} (hc : 0 < c) : PolyBounded (fun _ ↦ c) :=
  ⟨c, hc, 0, fun n ↦ by simp⟩

lemma PolyBounded.const_mul {p : ℕ → ℝ} (hp : PolyBounded p) {c : ℝ} (hc : 0 < c) :
    PolyBounded (fun n ↦ c * p n) := by
  obtain ⟨C, hC, d, hbound⟩ := hp
  refine ⟨c * C, mul_pos hc hC, d, fun n ↦ ?_⟩
  calc c * p n ≤ c * (C * ((n : ℝ) + 1) ^ d) :=
        mul_le_mul_of_nonneg_left (hbound n) hc.le
    _ = (c * C) * ((n : ℝ) + 1) ^ d := by ring

lemma PolyBounded.mul {p q : ℕ → ℝ} (hp : PolyBounded p) (hq : PolyBounded q)
    (_hp0 : ∀ n, 0 ≤ p n) (hq0 : ∀ n, 0 ≤ q n) :
    PolyBounded (fun n ↦ p n * q n) := by
  obtain ⟨C₁, hC₁, d₁, h1⟩ := hp
  obtain ⟨C₂, hC₂, d₂, h2⟩ := hq
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, d₁ + d₂, fun n ↦ ?_⟩
  calc p n * q n
      ≤ (C₁ * ((n : ℝ) + 1) ^ d₁) * (C₂ * ((n : ℝ) + 1) ^ d₂) :=
        mul_le_mul (h1 n) (h2 n) (hq0 n) (by positivity)
    _ = (C₁ * C₂) * ((n : ℝ) + 1) ^ (d₁ + d₂) := by rw [pow_add]; ring

lemma PolyBounded.id : PolyBounded (fun n : ℕ ↦ (n : ℝ)) :=
  ⟨1, one_pos, 1, fun n ↦ by simp⟩

lemma PolyBounded.nat_mul {p : ℕ → ℝ} (hp : PolyBounded p) (hp0 : ∀ n, 0 ≤ p n) :
    PolyBounded (fun n ↦ (n : ℝ) * p n) :=
  PolyBounded.id.mul hp (fun n ↦ Nat.cast_nonneg n) hp0

/-- For any `c > 0` and polynomially bounded `p > 0`, `exp (-c * n) ≤ 1 / p n` for all
sufficiently large `n`. -/
lemma exp_neg_mul_le_inv_poly {c : ℝ} (hc : 0 < c) {p : ℕ → ℝ} (hp : PolyBounded p)
    (hp0 : ∀ n, 0 < p n) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, Real.exp (-c * (n : ℝ)) ≤ 1 / p n := by
  obtain ⟨C, hC, d, hbound⟩ := hp
  have hc_pos : 0 < c := hc
  obtain ⟨M, hM⟩ := exists_nat_gt ((C * ((d + 1).factorial : ℝ) * (2 : ℝ) ^ d) / c ^ (d + 1))
  refine ⟨max 1 M, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left 1 M) hn
  have hnM : M ≤ n := le_trans (le_max_right 1 M) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have h1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn1]
  have hpow : ((n : ℝ) + 1) ^ d ≤ (2 : ℝ) ^ d * (n : ℝ) ^ d := by
    calc ((n : ℝ) + 1) ^ d ≤ (2 * (n : ℝ)) ^ d :=
          pow_le_pow_left₀ (by positivity) h1 d
      _ = (2 : ℝ) ^ d * (n : ℝ) ^ d := mul_pow 2 (n : ℝ) d
  have hexp_ge : (c * (n : ℝ)) ^ (d + 1) / ((d + 1).factorial : ℝ) ≤ Real.exp (c * (n : ℝ)) :=
    Real.pow_div_factorial_le_exp (c * (n : ℝ)) (by positivity) (d + 1)
  have hfac_pos : (0 : ℝ) < ((d + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hMn : ((M : ℝ)) ≤ (n : ℝ) := by exact_mod_cast hnM
  have hC_bound : C * ((n : ℝ) + 1) ^ d ≤ Real.exp (c * (n : ℝ)) := by
    have hstep1 : C * ((n : ℝ) + 1) ^ d ≤ C * (2 : ℝ) ^ d * (n : ℝ) ^ d := by
      calc C * ((n : ℝ) + 1) ^ d ≤ C * ((2 : ℝ) ^ d * (n : ℝ) ^ d) :=
            mul_le_mul_of_nonneg_left hpow hC.le
        _ = C * (2 : ℝ) ^ d * (n : ℝ) ^ d := by ring
    have hstep2 : C * (2 : ℝ) ^ d * (n : ℝ) ^ d ≤
        (c * (n : ℝ)) ^ (d + 1) / ((d + 1).factorial : ℝ) := by
      rw [le_div_iff₀ hfac_pos, mul_pow, pow_succ]
      have hM_ineq : C * ((d + 1).factorial : ℝ) * (2 : ℝ) ^ d < c ^ (d + 1) * (n : ℝ) := by
        have hlt := lt_of_lt_of_le hM hMn
        rw [div_lt_iff₀ (pow_pos hc_pos (d + 1))] at hlt
        linarith
      have hnd : 0 ≤ (n : ℝ) ^ d := by positivity
      calc C * (2 : ℝ) ^ d * (n : ℝ) ^ d * ((d + 1).factorial : ℝ)
          = (C * ((d + 1).factorial : ℝ) * (2 : ℝ) ^ d) * (n : ℝ) ^ d := by ring
        _ ≤ (c ^ (d + 1) * (n : ℝ)) * (n : ℝ) ^ d :=
            mul_le_mul_of_nonneg_right hM_ineq.le hnd
        _ = c ^ d * c * ((n : ℝ) ^ d * (n : ℝ)) := by ring
    linarith
  have hp_le_exp : p n ≤ Real.exp (c * (n : ℝ)) := le_trans (hbound n) hC_bound
  have hexp_inv : Real.exp (-c * (n : ℝ)) = 1 / Real.exp (c * (n : ℝ)) := by
    rw [show -c * (n : ℝ) = -(c * (n : ℝ)) by ring, Real.exp_neg, one_div]
  rw [hexp_inv]
  exact one_div_le_one_div_of_le (hp0 n) hp_le_exp

/-! ### Finite Distributions and Statistical Distance -/

/-- A finite probability distribution on `α`. -/
structure FinDist (α : Type*) [Fintype α] where
  /-- Probability mass function. -/
  prob : α → ℝ
  /-- Nonnegativity. -/
  nonneg : ∀ x, 0 ≤ prob x
  /-- Unit total mass. -/
  sum_eq_one : ∑ x : α, prob x = 1

namespace FinDist

/-- Dirac (point-mass) distribution. -/
@[expose] noncomputable def pure {α : Type*} [Fintype α] [DecidableEq α] (a : α) : FinDist α where
  prob x := if x = a then 1 else 0
  nonneg x := by split_ifs <;> norm_num
  sum_eq_one := by simp

/-- Pushforward distribution along `f : α → β`. -/
@[expose] noncomputable def map {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (μ : FinDist α) (f : α → β) : FinDist β where
  prob y := ∑ x : α, if f x = y then μ.prob x else 0
  nonneg y := Finset.sum_nonneg fun x _ ↦ by
    split_ifs
    · exact μ.nonneg x
    · exact le_rfl
  sum_eq_one := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact μ.sum_eq_one

/-- Monadic bind of finite distributions. -/
@[expose] noncomputable def bind {α β : Type*} [Fintype α] [Fintype β]
    (μ : FinDist α) (f : α → FinDist β) : FinDist β where
  prob y := ∑ x : α, μ.prob x * (f x).prob y
  nonneg y := Finset.sum_nonneg fun x _ ↦ mul_nonneg (μ.nonneg x) ((f x).nonneg y)
  sum_eq_one := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (f _).sum_eq_one, mul_one]
    exact μ.sum_eq_one

/-- Uniform distribution on a nonempty finite type. -/
@[expose] noncomputable def uniform (α : Type*) [Fintype α] [Nonempty α] : FinDist α where
  prob _ := 1 / (Fintype.card α : ℝ)
  nonneg _ := by positivity
  sum_eq_one := by
    have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [hcard]

/-- Bernoulli distribution with success probability `q ∈ [0, 1]`. -/
@[expose] noncomputable def bernoulli (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : FinDist Bool where
  prob b := if b then q else 1 - q
  nonneg b := by cases b <;> simp <;> linarith
  sum_eq_one := by simp

/-- Product of `m` i.i.d. copies of `μ`. -/
@[expose] noncomputable def iid (m : ℕ) {α : Type*} [Fintype α] (μ : FinDist α) :
    FinDist (Fin m → α) where
  prob v := ∏ i : Fin m, μ.prob (v i)
  nonneg v := Finset.prod_nonneg fun i _ ↦ μ.nonneg (v i)
  sum_eq_one := by
    have h := Fintype.prod_sum (fun (i : Fin m) (a : α) ↦ μ.prob a)
    simpa [μ.sum_eq_one] using h.symm

lemma pure_bind {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (a : α) (f : α → FinDist β) : (FinDist.pure a).bind f = f a := by
  cases hfa : f a with
  | mk prob nonneg sum_eq_one =>
    simp only [FinDist.bind, FinDist.pure, FinDist.mk.injEq]
    funext b
    simp [hfa]

lemma bind_assoc {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (μ : FinDist α) (f : α → FinDist β) (g : β → FinDist γ) :
    (μ.bind f).bind g = μ.bind (fun a ↦ (f a).bind g) := by
  simp only [FinDist.bind, FinDist.mk.injEq]
  funext c
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ by ring

end FinDist

/-- Event probability `P_μ[E]` for a Boolean predicate `E : α → Bool`. -/
@[expose] noncomputable def eventProb {α : Type*} [Fintype α] (μ : FinDist α)
    (E : α → Bool) : ℝ :=
  ∑ x : α, if E x then μ.prob x else 0

lemma eventProb_nonneg {α : Type*} [Fintype α] (μ : FinDist α) (E : α → Bool) :
    0 ≤ eventProb μ E :=
  Finset.sum_nonneg fun x _ ↦ by split_ifs <;> [exact μ.nonneg x; exact le_rfl]

lemma eventProb_le_one {α : Type*} [Fintype α] (μ : FinDist α) (E : α → Bool) :
    eventProb μ E ≤ 1 := by
  calc eventProb μ E ≤ ∑ x : α, μ.prob x :=
        Finset.sum_le_sum fun x _ ↦ by split_ifs <;> [exact le_rfl; exact μ.nonneg x]
    _ = 1 := μ.sum_eq_one

lemma eventProb_mono {α : Type*} [Fintype α] (μ : FinDist α) (E F : α → Bool)
    (hEF : ∀ x, E x = true → F x = true) :
    eventProb μ E ≤ eventProb μ F := by
  refine Finset.sum_le_sum fun x _ ↦ ?_
  cases hE : E x <;> cases hF : F x <;> simp_all [μ.nonneg x]

lemma eventProb_union_le {α : Type*} [Fintype α] (μ : FinDist α) (E A B : α → Bool)
    (hcover : ∀ x, E x = true → A x = true ∨ B x = true) :
    eventProb μ E ≤ eventProb μ A + eventProb μ B := by
  have h1 : eventProb μ E ≤ eventProb μ (fun x ↦ A x || B x) :=
    eventProb_mono μ E (fun x ↦ A x || B x) fun x hx ↦ by
      rcases hcover x hx with hA | hB
      · simp [hA]
      · simp [hB]
  have h2 : eventProb μ (fun x ↦ A x || B x) ≤ eventProb μ A + eventProb μ B := by
    simp only [eventProb, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases hA : A x = true <;> by_cases hB : B x = true <;> simp [hA, hB, μ.nonneg x]
  linarith

lemma eventProb_split {α : Type*} [Fintype α] (μ : FinDist α) (E R : α → Bool) :
    eventProb μ E =
      eventProb μ (fun x ↦ E x && !R x) + eventProb μ (fun x ↦ E x && R x) := by
  simp only [eventProb, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hE : E x = true <;> by_cases hR : R x = true <;> simp [hE, hR]

lemma eventProb_compl {α : Type*} [Fintype α] (μ : FinDist α) (E : α → Bool) :
    eventProb μ (fun x ↦ !E x) = 1 - eventProb μ E := by
  have hsum : eventProb μ (fun x ↦ !E x) + eventProb μ E = 1 := by
    simp only [eventProb, ← Finset.sum_add_distrib]
    have hcongr : ∑ x : α, ((if (!E x) = true then μ.prob x else 0) +
        (if E x = true then μ.prob x else 0)) = ∑ x : α, μ.prob x := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hE : E x = true <;> simp [hE]
    rw [hcongr, μ.sum_eq_one]
  linarith

lemma eventProb_bind {α β : Type*} [Fintype α] [Fintype β]
    (μ : FinDist α) (f : α → FinDist β) (E : β → Bool) :
    eventProb (μ.bind f) E = ∑ x : α, μ.prob x * eventProb (f x) E := by
  simp only [eventProb, FinDist.bind]
  have hrewrite :
      ∑ y : β, (if E y = true then ∑ x : α, μ.prob x * (f x).prob y else 0) =
        ∑ y : β, ∑ x : α, μ.prob x * (if E y = true then (f x).prob y else 0) := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hE : E y = true <;> simp [hE]
  rw [hrewrite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.mul_sum]

/-- Statistical (total variation) distance `Δ(μ, ν) = (1/2) * ∑ x, |μ x - ν x|`. -/
@[expose] noncomputable def statDist {α : Type*} [Fintype α] (μ ν : FinDist α) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : α, |μ.prob x - ν.prob x|

lemma statDist_nonneg {α : Type*} [Fintype α] (μ ν : FinDist α) : 0 ≤ statDist μ ν := by
  unfold statDist
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

lemma statDist_symm {α : Type*} [Fintype α] (μ ν : FinDist α) :
    statDist μ ν = statDist ν μ := by
  unfold statDist
  congr 1
  refine Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _

lemma statDist_triangle {α : Type*} [Fintype α] (μ ν ρ : FinDist α) :
    statDist μ ρ ≤ statDist μ ν + statDist ν ρ := by
  unfold statDist
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ abs_sub_le _ _ _) (by norm_num)

/-- Data-processing inequality for `FinDist.bind`: post-processing cannot increase `statDist`. -/
lemma statDist_bind_le {α β : Type*} [Fintype α] [Fintype β]
    (μ ν : FinDist α) (f : α → FinDist β) :
    statDist (μ.bind f) (ν.bind f) ≤ statDist μ ν := by
  unfold statDist FinDist.bind
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ∑ y : β, |∑ x : α, μ.prob x * (f x).prob y - ∑ x : α, ν.prob x * (f x).prob y|
      = ∑ y : β, |∑ x : α, (μ.prob x - ν.prob x) * (f x).prob y| := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun x _ ↦ by ring
    _ ≤ ∑ y : β, ∑ x : α, |(μ.prob x - ν.prob x) * (f x).prob y| :=
        Finset.sum_le_sum fun y _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : α, ∑ y : β, |μ.prob x - ν.prob x| * (f x).prob y := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        rw [abs_mul, abs_of_nonneg ((f x).nonneg y)]
    _ = ∑ x : α, |μ.prob x - ν.prob x| := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Finset.mul_sum, (f x).sum_eq_one, mul_one]

/-- For any `[0, 1]`-valued test function `f`, `|E_μ[f] - E_ν[f]| ≤ statDist μ ν`. -/
lemma abs_expectation_sub_le_statDist {α : Type*} [Fintype α] (μ ν : FinDist α)
    (f : α → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    |∑ x : α, μ.prob x * f x - ∑ x : α, ν.prob x * f x| ≤ statDist μ ν := by
  classical
  have hsum0 : ∑ x : α, (μ.prob x - ν.prob x) = 0 := by
    rw [Finset.sum_sub_distrib, μ.sum_eq_one, ν.sum_eq_one, sub_self]
  have hpos_neg :
      ∑ x ∈ Finset.univ.filter (fun x ↦ 0 ≤ μ.prob x - ν.prob x), (μ.prob x - ν.prob x) =
        ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ (0 ≤ μ.prob x - ν.prob x)),
          (ν.prob x - μ.prob x) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x ↦ 0 ≤ μ.prob x - ν.prob x) (fun x ↦ μ.prob x - ν.prob x)
    rw [hsum0] at hsplit
    have hneg :
        ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ (0 ≤ μ.prob x - ν.prob x)),
            (ν.prob x - μ.prob x) =
          -∑ x ∈ Finset.univ.filter (fun x ↦ ¬ (0 ≤ μ.prob x - ν.prob x)),
            (μ.prob x - ν.prob x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    linarith
  have habs_sum :
      ∑ x : α, |μ.prob x - ν.prob x| =
        2 * ∑ x ∈ Finset.univ.filter (fun x ↦ 0 ≤ μ.prob x - ν.prob x), (μ.prob x - ν.prob x) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ 0 ≤ μ.prob x - ν.prob x)]
    have h1 :
        ∑ x ∈ Finset.univ.filter (fun x ↦ 0 ≤ μ.prob x - ν.prob x), |μ.prob x - ν.prob x| =
          ∑ x ∈ Finset.univ.filter (fun x ↦ 0 ≤ μ.prob x - ν.prob x), (μ.prob x - ν.prob x) :=
      Finset.sum_congr rfl fun x hx ↦ abs_of_nonneg (Finset.mem_filter.mp hx).2
    have h2 :
        ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ (0 ≤ μ.prob x - ν.prob x)), |μ.prob x - ν.prob x| =
          ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ (0 ≤ μ.prob x - ν.prob x)), (ν.prob x - μ.prob x) :=
      Finset.sum_congr rfl fun x hx ↦ by
        rw [abs_of_neg (not_le.mp (Finset.mem_filter.mp hx).2)]
        ring
    rw [h1, h2, ← hpos_neg, two_mul]
  have hstat_eq :
      statDist μ ν =
        ∑ x ∈ Finset.univ.filter (fun x ↦ 0 ≤ μ.prob x - ν.prob x), (μ.prob x - ν.prob x) := by
    rw [statDist, habs_sum]
    ring
  have hdiff :
      ∑ x : α, μ.prob x * f x - ∑ x : α, ν.prob x * f x =
        ∑ x : α, (μ.prob x - ν.prob x) * f x := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hdiff, hstat_eq, abs_le]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ 0 ≤ μ.prob x - ν.prob x)]
  constructor
  · have h1 :
        0 ≤ ∑ x ∈ Finset.univ.filter (fun x ↦ 0 ≤ μ.prob x - ν.prob x),
          (μ.prob x - ν.prob x) * f x :=
      Finset.sum_nonneg fun x hx ↦ mul_nonneg (Finset.mem_filter.mp hx).2 (hf0 x)
    have h2 :
        ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ (0 ≤ μ.prob x - ν.prob x)), (μ.prob x - ν.prob x) ≤
          ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ (0 ≤ μ.prob x - ν.prob x)),
            (μ.prob x - ν.prob x) * f x := by
      refine Finset.sum_le_sum fun x hx ↦ ?_
      have hxneg : μ.prob x - ν.prob x ≤ 0 := le_of_not_ge (Finset.mem_filter.mp hx).2
      nlinarith [hf1 x]
    have hneg_sum :
        -∑ x ∈ Finset.univ.filter (fun x ↦ 0 ≤ μ.prob x - ν.prob x), (μ.prob x - ν.prob x) =
          ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ (0 ≤ μ.prob x - ν.prob x)),
            (μ.prob x - ν.prob x) := by
      rw [hpos_neg, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    linarith
  · have h1 :
        ∑ x ∈ Finset.univ.filter (fun x ↦ 0 ≤ μ.prob x - ν.prob x),
            (μ.prob x - ν.prob x) * f x ≤
          ∑ x ∈ Finset.univ.filter (fun x ↦ 0 ≤ μ.prob x - ν.prob x), (μ.prob x - ν.prob x) := by
      refine Finset.sum_le_sum fun x hx ↦ ?_
      have hxp : 0 ≤ μ.prob x - ν.prob x := (Finset.mem_filter.mp hx).2
      nlinarith [hf1 x]
    have h2 :
        ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ (0 ≤ μ.prob x - ν.prob x)),
            (μ.prob x - ν.prob x) * f x ≤ 0 :=
      Finset.sum_nonpos fun x hx ↦
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge (Finset.mem_filter.mp hx).2) (hf0 x)
    linarith

lemma abs_eventProb_sub_le_statDist {α : Type*} [Fintype α] (μ ν : FinDist α) (E : α → Bool) :
    |eventProb μ E - eventProb ν E| ≤ statDist μ ν := by
  have heq : ∀ ρ : FinDist α, eventProb ρ E = ∑ x : α, ρ.prob x * (if E x then 1 else 0) := by
    intro ρ
    simp only [eventProb]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    cases E x <;> simp
  rw [heq μ, heq ν]
  exact abs_expectation_sub_le_statDist μ ν (fun x ↦ if E x then 1 else 0)
    (fun x ↦ by cases E x <;> norm_num) (fun x ↦ by cases E x <;> norm_num)

/-- Standard exponential bound: `(1 - 1 / m) ^ (n * m) ≤ exp (-n)` for `1 ≤ m`. -/
lemma one_sub_inv_pow_le_exp_neg {n m : ℕ} (hm : 1 ≤ m) :
    (1 - 1 / (m : ℝ)) ^ (n * m) ≤ Real.exp (-n) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1 : 0 ≤ 1 - 1 / (m : ℝ) := by
    rw [sub_nonneg, div_le_one hm0]
    exact_mod_cast hm
  have h2 : 1 - 1 / (m : ℝ) ≤ Real.exp (-(1 / (m : ℝ))) := by
    have := Real.add_one_le_exp (-(1 / (m : ℝ)))
    linarith
  calc
    (1 - 1 / (m : ℝ)) ^ (n * m) ≤ (Real.exp (-(1 / (m : ℝ)))) ^ (n * m) :=
      pow_le_pow_left₀ h1 h2 _
    _ = Real.exp (((n * m : ℕ) : ℝ) * -(1 / (m : ℝ))) := (Real.exp_nat_mul _ _).symm
    _ = Real.exp (-n) := by
      congr 1
      push_cast
      field_simp [hm0.ne']

/-! ### Chernoff Bounds for I.I.D. Bernoulli Trials (Theorem 5) -/

/-- Number of `true` entries in a Boolean vector `v : Fin m → Bool`. -/
@[expose] def countTrue {m : ℕ} (v : Fin m → Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ v i = true).card

private lemma countTrue_eq_sum {m : ℕ} (v : Fin m → Bool) :
    (countTrue v : ℝ) = ∑ i : Fin m, if v i then (1 : ℝ) else 0 := by
  simp [countTrue]

private lemma iid_bernoulli_mgf (m : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (t : ℝ) :
    ∑ v : Fin m → Bool, (FinDist.iid m (FinDist.bernoulli q hq0 hq1)).prob v *
        Real.exp (t * (countTrue v : ℝ)) =
      ((1 - q) + q * Real.exp t) ^ m := by
  have hterm : ∀ v : Fin m → Bool,
      (FinDist.iid m (FinDist.bernoulli q hq0 hq1)).prob v * Real.exp (t * (countTrue v : ℝ)) =
        ∏ i : Fin m, (FinDist.bernoulli q hq0 hq1).prob (v i) *
          Real.exp (if v i then t else 0) := by
    intro v
    rw [FinDist.iid, countTrue_eq_sum, Finset.mul_sum]
    have hexp : Real.exp (∑ i : Fin m, t * (if v i then (1 : ℝ) else 0)) =
        ∏ i : Fin m, Real.exp (if v i then t else 0) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      cases v i <;> simp
    rw [hexp, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  have hprod := Fintype.prod_sum (fun (i : Fin m) (b : Bool) ↦
    (FinDist.bernoulli q hq0 hq1).prob b * Real.exp (if b then t else 0))
  rw [← hprod]
  simp only [FinDist.bernoulli, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Real.exp_zero,
    mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring_nf

private lemma markov_exp_upper {α : Type*} [Fintype α] (μ : FinDist α) (X : α → ℝ)
    (t a : ℝ) (ht : 0 ≤ t) :
    eventProb μ (fun x ↦ decide (a ≤ X x)) ≤
      Real.exp (-(t * a)) * ∑ x : α, μ.prob x * Real.exp (t * X x) := by
  have h1 : Real.exp (t * a) * eventProb μ (fun x ↦ decide (a ≤ X x)) ≤
      ∑ x : α, μ.prob x * Real.exp (t * X x) := by
    simp only [eventProb, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases hax : a ≤ X x
    · simp only [decide_eq_true_eq.mpr hax, ↓reduceIte]
      rw [mul_comm (Real.exp (t * a)) (μ.prob x)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hax ht))
        (μ.nonneg x)
    · simp only [decide_eq_true_eq, hax, ↓reduceIte, mul_zero]
      exact mul_nonneg (μ.nonneg x) (Real.exp_pos _).le
  have hexp_pos : 0 < Real.exp (t * a) := Real.exp_pos _
  calc eventProb μ (fun x ↦ decide (a ≤ X x))
      = Real.exp (-(t * a)) * (Real.exp (t * a) * eventProb μ (fun x ↦ decide (a ≤ X x))) := by
        rw [Real.exp_neg, ← mul_assoc, inv_mul_cancel₀ hexp_pos.ne', one_mul]
    _ ≤ Real.exp (-(t * a)) * ∑ x : α, μ.prob x * Real.exp (t * X x) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le

private lemma markov_exp_lower {α : Type*} [Fintype α] (μ : FinDist α) (X : α → ℝ)
    (t a : ℝ) (ht : 0 ≤ t) :
    eventProb μ (fun x ↦ decide (X x ≤ a)) ≤
      Real.exp (t * a) * ∑ x : α, μ.prob x * Real.exp (-t * X x) := by
  have h1 : Real.exp (-t * a) * eventProb μ (fun x ↦ decide (X x ≤ a)) ≤
      ∑ x : α, μ.prob x * Real.exp (-t * X x) := by
    simp only [eventProb, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases hax : X x ≤ a
    · simp only [decide_eq_true_eq.mpr hax, ↓reduceIte]
      rw [mul_comm (Real.exp (-t * a)) (μ.prob x)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (μ.nonneg x)
      nlinarith
    · simp only [decide_eq_true_eq, hax, ↓reduceIte, mul_zero]
      exact mul_nonneg (μ.nonneg x) (Real.exp_pos _).le
  have hexp_pos : 0 < Real.exp (-t * a) := Real.exp_pos _
  calc eventProb μ (fun x ↦ decide (X x ≤ a))
      = Real.exp (t * a) * (Real.exp (-t * a) * eventProb μ (fun x ↦ decide (X x ≤ a))) := by
        rw [show -t * a = -(t * a) by ring, Real.exp_neg, ← mul_assoc,
          mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]
    _ ≤ Real.exp (t * a) * ∑ x : α, μ.prob x * Real.exp (-t * X x) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le

/-- Multiplicative Chernoff upper tail for `δ = 1/2` with upper bound `q ≤ qMax`:
`P[countTrue ≥ 1.5 * m * qMax] ≤ exp (-m * qMax / 24)`. -/
lemma chernoff_mult_above_half (m : ℕ) {q qMax : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hqMax : q ≤ qMax) (hqMax0 : 0 ≤ qMax) :
    eventProb (FinDist.iid m (FinDist.bernoulli q hq0 hq1))
        (fun v ↦ decide ((3 / 2 : ℝ) * (m : ℝ) * qMax ≤ (countTrue v : ℝ))) ≤
      Real.exp (-((m : ℝ) * qMax / 24)) := by
  let t : ℝ := Real.log (3 / 2)
  have ht : 0 ≤ t := Real.log_nonneg (by norm_num)
  have hmk := markov_exp_upper (FinDist.iid m (FinDist.bernoulli q hq0 hq1))
    (fun v ↦ (countTrue v : ℝ)) t ((3 / 2 : ℝ) * (m : ℝ) * qMax) ht
  rw [iid_bernoulli_mgf m hq0 hq1 t] at hmk
  have hexpt : Real.exp t = 3 / 2 := Real.exp_log (by norm_num)
  have hbase : (1 - q) + q * Real.exp t ≤ Real.exp (qMax / 2) := by
    rw [hexpt]
    have hq_le : (1 - q) + q * (3 / 2) ≤ (1 - qMax) + qMax * (3 / 2) := by linarith
    have := Real.add_one_le_exp (qMax / 2)
    linarith
  have hpow : ((1 - q) + q * Real.exp t) ^ m ≤ Real.exp ((m : ℝ) * (qMax / 2)) := by
    calc ((1 - q) + q * Real.exp t) ^ m ≤ (Real.exp (qMax / 2)) ^ m :=
          pow_le_pow_left₀ (by positivity) hbase m
      _ = Real.exp ((m : ℝ) * (qMax / 2)) := (Real.exp_nat_mul (qMax / 2) m).symm
  have hlog : (13 : ℝ) / 36 ≤ t := by
    have h1 : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
      have ha : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
      rw [Real.exp_neg] at ha
      rw [← inv_inv (Real.exp (1 / 4 : ℝ))]
      rw [inv_le_comm₀ (inv_pos.mpr (Real.exp_pos _)) (by norm_num)]
      linarith
    have h2 : Real.exp (1 / 9 : ℝ) ≤ 9 / 8 := by
      have ha : (8 / 9 : ℝ) ≤ Real.exp (-(1 / 9 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 9 : ℝ))]
      rw [Real.exp_neg] at ha
      rw [← inv_inv (Real.exp (1 / 9 : ℝ))]
      rw [inv_le_comm₀ (inv_pos.mpr (Real.exp_pos _)) (by norm_num)]
      linarith
    have hexp_le : Real.exp ((13 : ℝ) / 36) ≤ 3 / 2 := by
      calc Real.exp ((13 : ℝ) / 36) = Real.exp (1 / 4 + 1 / 9) := by norm_num
        _ = Real.exp (1 / 4) * Real.exp (1 / 9) := Real.exp_add _ _
        _ ≤ (4 / 3) * (9 / 8) := mul_le_mul h1 h2 (Real.exp_pos _).le (by norm_num)
        _ = 3 / 2 := by norm_num
    rw [← Real.log_exp ((13 : ℝ) / 36)]
    exact Real.log_le_log (Real.exp_pos _) hexp_le
  have hexp_bound : Real.exp (-(t * ((3 / 2 : ℝ) * (m : ℝ) * qMax))) *
      Real.exp ((m : ℝ) * (qMax / 2)) ≤ Real.exp (-((m : ℝ) * qMax / 24)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have hmq : 0 ≤ (m : ℝ) * qMax := mul_nonneg (Nat.cast_nonneg m) hqMax0
    nlinarith
  calc eventProb (FinDist.iid m (FinDist.bernoulli q hq0 hq1))
        (fun v ↦ decide ((3 / 2 : ℝ) * (m : ℝ) * qMax ≤ (countTrue v : ℝ)))
      ≤ Real.exp (-(t * ((3 / 2 : ℝ) * (m : ℝ) * qMax))) *
          ((1 - q) + q * Real.exp t) ^ m := hmk
    _ ≤ Real.exp (-(t * ((3 / 2 : ℝ) * (m : ℝ) * qMax))) *
          Real.exp ((m : ℝ) * (qMax / 2)) :=
        mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    _ ≤ Real.exp (-((m : ℝ) * qMax / 24)) := hexp_bound

/-- Multiplicative Chernoff lower tail for `δ = 1/4`:
`P[countTrue ≤ (3/4) * m * q] ≤ exp (-m * q / 32)`. -/
lemma chernoff_mult_below_quarter (m : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    eventProb (FinDist.iid m (FinDist.bernoulli q hq0 hq1))
        (fun v ↦ decide ((countTrue v : ℝ) ≤ (3 / 4 : ℝ) * (m : ℝ) * q)) ≤
      Real.exp (-((m : ℝ) * q / 32)) := by
  let t : ℝ := -Real.log (3 / 4)
  have ht : 0 ≤ t := by
    simp only [t, neg_nonneg]
    exact Real.log_nonpos (by norm_num) (by norm_num)
  have hmk := markov_exp_lower (FinDist.iid m (FinDist.bernoulli q hq0 hq1))
    (fun v ↦ (countTrue v : ℝ)) t ((3 / 4 : ℝ) * (m : ℝ) * q) ht
  rw [iid_bernoulli_mgf m hq0 hq1 (-t)] at hmk
  have hexpt : Real.exp (-t) = 3 / 4 := by
    simp only [t, neg_neg]
    exact Real.exp_log (by norm_num)
  have hbase : (1 - q) + q * Real.exp (-t) ≤ Real.exp (-(q / 4)) := by
    rw [hexpt]
    have := Real.add_one_le_exp (-(q / 4))
    linarith
  have hpow : ((1 - q) + q * Real.exp (-t)) ^ m ≤ Real.exp ((m : ℝ) * -(q / 4)) := by
    calc ((1 - q) + q * Real.exp (-t)) ^ m ≤ (Real.exp (-(q / 4))) ^ m :=
          pow_le_pow_left₀ (by positivity) hbase m
      _ = Real.exp ((m : ℝ) * -(q / 4)) := (Real.exp_nat_mul (-(q / 4)) m).symm
  have hlog : t ≤ 7 / 24 := by
    have hsum : (1 : ℝ) + (7 / 24 : ℝ) + (7 / 24 : ℝ) ^ 2 / 2 ≤ Real.exp (7 / 24) := by
      have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 7 / 24 by norm_num) 3
      simpa [Finset.sum_range_succ, Nat.factorial] using h
    have hexp_ge : (4 / 3 : ℝ) ≤ Real.exp (7 / 24) := by linarith
    have hlog_le : Real.log (4 / 3) ≤ 7 / 24 := by
      rw [← Real.log_exp (7 / 24)]
      exact Real.log_le_log (by norm_num) hexp_ge
    have ht_eq : t = Real.log (4 / 3) := by
      simp only [t]
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
      ring
    linarith
  have hexp_bound : Real.exp (t * ((3 / 4 : ℝ) * (m : ℝ) * q)) * Real.exp ((m : ℝ) * -(q / 4)) ≤
      Real.exp (-((m : ℝ) * q / 32)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have hmq : 0 ≤ (m : ℝ) * q := mul_nonneg (Nat.cast_nonneg m) hq0
    nlinarith
  calc eventProb (FinDist.iid m (FinDist.bernoulli q hq0 hq1))
        (fun v ↦ decide ((countTrue v : ℝ) ≤ (3 / 4 : ℝ) * (m : ℝ) * q))
      ≤ Real.exp (t * ((3 / 4 : ℝ) * (m : ℝ) * q)) * ((1 - q) + q * Real.exp (-t)) ^ m := hmk
    _ ≤ Real.exp (t * ((3 / 4 : ℝ) * (m : ℝ) * q)) * Real.exp ((m : ℝ) * -(q / 4)) :=
        mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    _ ≤ Real.exp (-((m : ℝ) * q / 32)) := hexp_bound

private lemma exp_sub_one_le_add_sq {t : ℝ} (_ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp t - 1 ≤ t + 2 * t ^ 2 := by
  have hexp_neg : 1 - t ≤ (Real.exp t)⁻¹ := by
    rw [← Real.exp_neg t]
    linarith [Real.add_one_le_exp (-t)]
  have h1mt : 0 < 1 - t := by linarith
  have hexp_le : Real.exp t ≤ 1 / (1 - t) := by
    rw [one_div, ← inv_inv (Real.exp t)]
    exact inv_anti₀ h1mt hexp_neg
  have hdiv : 1 / (1 - t) ≤ 1 + t + 2 * t ^ 2 := by
    rw [div_le_iff₀ h1mt]
    have h12 : 0 ≤ 1 - 2 * t := by linarith
    have hmul : 0 ≤ t ^ 2 * (1 - 2 * t) := mul_nonneg (sq_nonneg t) h12
    linarith
  linarith

private lemma countTrue_le_m {m : ℕ} (v : Fin m → Bool) : (countTrue v : ℝ) ≤ m := by
  have h : countTrue v ≤ m := by
    simpa [countTrue] using
      Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun i ↦ v i = true)
  exact_mod_cast h

/-- Additive Chernoff/Hoeffding bound for i.i.d. Bernoulli trials:
`P[|countTrue - m * q| ≥ Δ] ≤ 2 * exp (-Δ^2 / (8 * m))` for `0 < Δ` and `1 ≤ m`. -/
lemma chernoff_add (m : ℕ) (hm : 1 ≤ m) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    eventProb (FinDist.iid m (FinDist.bernoulli q hq0 hq1))
        (fun v ↦ decide (Δ ≤ |(countTrue v : ℝ) - (m : ℝ) * q|)) ≤
      2 * Real.exp (-(Δ ^ 2 / (8 * (m : ℝ)))) := by
  have hcov : ∀ v : Fin m → Bool,
      decide (Δ ≤ |(countTrue v : ℝ) - (m : ℝ) * q|) = true →
        decide ((m : ℝ) * q + Δ ≤ (countTrue v : ℝ)) = true ∨
          decide ((countTrue v : ℝ) ≤ (m : ℝ) * q - Δ) = true := by
    intro v hv
    simp only [decide_eq_true_eq] at hv ⊢
    rcases le_abs.mp hv with h1 | h2
    · left; linarith
    · right; linarith
  have hunion := eventProb_union_le (FinDist.iid m (FinDist.bernoulli q hq0 hq1))
    (fun v ↦ decide (Δ ≤ |(countTrue v : ℝ) - (m : ℝ) * q|))
    (fun v ↦ decide ((m : ℝ) * q + Δ ≤ (countTrue v : ℝ)))
    (fun v ↦ decide ((countTrue v : ℝ) ≤ (m : ℝ) * q - Δ))
    hcov
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  by_cases hbig : (m : ℝ) < Δ
  · have hzero1 : eventProb (FinDist.iid m (FinDist.bernoulli q hq0 hq1))
        (fun v ↦ decide ((m : ℝ) * q + Δ ≤ (countTrue v : ℝ))) = 0 := by
      simp only [eventProb]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      have hv_le : (countTrue v : ℝ) ≤ m := countTrue_le_m v
      have hmq : 0 ≤ (m : ℝ) * q := mul_nonneg hm_pos.le hq0
      have hnot : ¬ ((m : ℝ) * q + Δ ≤ (countTrue v : ℝ)) := by linarith
      simp [hnot]
    have hzero2 : eventProb (FinDist.iid m (FinDist.bernoulli q hq0 hq1))
        (fun v ↦ decide ((countTrue v : ℝ) ≤ (m : ℝ) * q - Δ)) = 0 := by
      simp only [eventProb]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      have hmq : (m : ℝ) * q ≤ m := mul_le_of_le_one_right hm_pos.le hq1
      have hnot : ¬ ((countTrue v : ℝ) ≤ (m : ℝ) * q - Δ) := by
        linarith [Nat.cast_nonneg (α := ℝ) (countTrue v)]
      simp [hnot]
    rw [hzero1, hzero2, add_zero] at hunion
    have hexp_pos : 0 ≤ 2 * Real.exp (-(Δ ^ 2 / (8 * (m : ℝ)))) := by positivity
    linarith
  · push Not at hbig
    let t : ℝ := Δ / (4 * (m : ℝ))
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 / 2 := by
      simp only [t]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hupper : eventProb (FinDist.iid m (FinDist.bernoulli q hq0 hq1))
          (fun v ↦ decide ((m : ℝ) * q + Δ ≤ (countTrue v : ℝ))) ≤
        Real.exp (-(Δ ^ 2 / (8 * (m : ℝ)))) := by
      have hmk := markov_exp_upper (FinDist.iid m (FinDist.bernoulli q hq0 hq1))
        (fun v ↦ (countTrue v : ℝ)) t ((m : ℝ) * q + Δ) ht0
      rw [iid_bernoulli_mgf m hq0 hq1 t] at hmk
      have hbase : (1 - q) + q * Real.exp t ≤ Real.exp (q * (t + 2 * t ^ 2)) := by
        have h1 : (1 - q) + q * Real.exp t = 1 + q * (Real.exp t - 1) := by ring
        rw [h1]
        have h2 := Real.add_one_le_exp (q * (Real.exp t - 1))
        have h3 : q * (Real.exp t - 1) ≤ q * (t + 2 * t ^ 2) :=
          mul_le_mul_of_nonneg_left (exp_sub_one_le_add_sq ht0 ht1) hq0
        linarith [Real.exp_le_exp.mpr h3]
      have hpow :
          ((1 - q) + q * Real.exp t) ^ m ≤ Real.exp ((m : ℝ) * (q * (t + 2 * t ^ 2))) := by
        calc ((1 - q) + q * Real.exp t) ^ m ≤ (Real.exp (q * (t + 2 * t ^ 2))) ^ m :=
              pow_le_pow_left₀ (by positivity) hbase m
          _ = Real.exp ((m : ℝ) * (q * (t + 2 * t ^ 2))) := (Real.exp_nat_mul _ m).symm
      have hexp_le :
          Real.exp (-(t * ((m : ℝ) * q + Δ))) * Real.exp ((m : ℝ) * (q * (t + 2 * t ^ 2))) ≤
          Real.exp (-(Δ ^ 2 / (8 * (m : ℝ)))) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        have hqt : (m : ℝ) * q * (2 * t ^ 2) ≤ (m : ℝ) * (2 * t ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hm_pos.le hq1) (by positivity)
        have hcalc : -(t * ((m : ℝ) * q + Δ)) + (m : ℝ) * (q * (t + 2 * t ^ 2)) ≤
            -(t * Δ) + (m : ℝ) * (2 * t ^ 2) := by linarith
        have hsubst : -(t * Δ) + (m : ℝ) * (2 * t ^ 2) = -(Δ ^ 2 / (8 * (m : ℝ))) := by
          simp only [t]; field_simp [hm_pos.ne']; ring
        linarith
      calc eventProb (FinDist.iid m (FinDist.bernoulli q hq0 hq1))
            (fun v ↦ decide ((m : ℝ) * q + Δ ≤ (countTrue v : ℝ)))
          ≤ Real.exp (-(t * ((m : ℝ) * q + Δ))) * ((1 - q) + q * Real.exp t) ^ m := hmk
        _ ≤ Real.exp (-(t * ((m : ℝ) * q + Δ))) *
              Real.exp ((m : ℝ) * (q * (t + 2 * t ^ 2))) :=
            mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
        _ ≤ Real.exp (-(Δ ^ 2 / (8 * (m : ℝ)))) := hexp_le
    have hlower : eventProb (FinDist.iid m (FinDist.bernoulli q hq0 hq1))
          (fun v ↦ decide ((countTrue v : ℝ) ≤ (m : ℝ) * q - Δ)) ≤
        Real.exp (-(Δ ^ 2 / (8 * (m : ℝ)))) := by
      have hmk := markov_exp_lower (FinDist.iid m (FinDist.bernoulli q hq0 hq1))
        (fun v ↦ (countTrue v : ℝ)) t ((m : ℝ) * q - Δ) ht0
      rw [iid_bernoulli_mgf m hq0 hq1 (-t)] at hmk
      have hneg_exp : Real.exp (-t) - 1 ≤ -t + 2 * t ^ 2 := by
        have h1 : Real.exp (-t) ≤ 1 - t + t ^ 2 := by
          have h1t : 0 < 1 + t := by linarith
          have hle : Real.exp (-t) ≤ 1 / (1 + t) := by
            rw [Real.exp_neg, one_div]
            have hadd : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
            exact inv_anti₀ h1t hadd
          have hpoly : 1 / (1 + t) ≤ 1 - t + t ^ 2 := by
            rw [div_le_iff₀ h1t]
            nlinarith [pow_nonneg ht0 3]
          linarith
        linarith [sq_nonneg t]
      have hbase : (1 - q) + q * Real.exp (-t) ≤ Real.exp (q * (-t + 2 * t ^ 2)) := by
        have h1 : (1 - q) + q * Real.exp (-t) = 1 + q * (Real.exp (-t) - 1) := by ring
        rw [h1]
        have h2 := Real.add_one_le_exp (q * (Real.exp (-t) - 1))
        have h3 : q * (Real.exp (-t) - 1) ≤ q * (-t + 2 * t ^ 2) :=
          mul_le_mul_of_nonneg_left hneg_exp hq0
        linarith [Real.exp_le_exp.mpr h3]
      have hpow :
          ((1 - q) + q * Real.exp (-t)) ^ m ≤ Real.exp ((m : ℝ) * (q * (-t + 2 * t ^ 2))) := by
        calc ((1 - q) + q * Real.exp (-t)) ^ m ≤ (Real.exp (q * (-t + 2 * t ^ 2))) ^ m :=
              pow_le_pow_left₀ (by positivity) hbase m
          _ = Real.exp ((m : ℝ) * (q * (-t + 2 * t ^ 2))) := (Real.exp_nat_mul _ m).symm
      have hexp_le :
          Real.exp (t * ((m : ℝ) * q - Δ)) * Real.exp ((m : ℝ) * (q * (-t + 2 * t ^ 2))) ≤
          Real.exp (-(Δ ^ 2 / (8 * (m : ℝ)))) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        have hqt : (m : ℝ) * q * (2 * t ^ 2) ≤ (m : ℝ) * (2 * t ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hm_pos.le hq1) (by positivity)
        have hcalc : t * ((m : ℝ) * q - Δ) + (m : ℝ) * (q * (-t + 2 * t ^ 2)) ≤
            -(t * Δ) + (m : ℝ) * (2 * t ^ 2) := by linarith
        have hsubst : -(t * Δ) + (m : ℝ) * (2 * t ^ 2) = -(Δ ^ 2 / (8 * (m : ℝ))) := by
          simp only [t]; field_simp [hm_pos.ne']; ring
        linarith
      calc eventProb (FinDist.iid m (FinDist.bernoulli q hq0 hq1))
            (fun v ↦ decide ((countTrue v : ℝ) ≤ (m : ℝ) * q - Δ))
          ≤ Real.exp (t * ((m : ℝ) * q - Δ)) * ((1 - q) + q * Real.exp (-t)) ^ m := hmk
        _ ≤ Real.exp (t * ((m : ℝ) * q - Δ)) *
              Real.exp ((m : ℝ) * (q * (-t + 2 * t ^ 2))) :=
            mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
        _ ≤ Real.exp (-(Δ ^ 2 / (8 * (m : ℝ)))) := hexp_le
    linarith

/-! ### Computational Model & Genuine Cryptographic Primitives -/

/-- Binary strings of length `n`. -/
abbrev BitString (n : ℕ) := Fin n → Bool

/-- A language over binary strings, represented by its length-indexed indicator. -/
abbrev Lang := ∀ n : ℕ, BitString n → Bool

/-- Abstract model of uniform and non-uniform polynomial-time randomized computation
(Section 2.2), closed under standard polynomial-time combinators and Adleman's theorem
(`ioBPP/poly ⊆ ioP/poly`, Remark 6). -/
inductive CompModel where
  | mk
    -- Uniform PPT predicate on length-indexed randomized maps.
    (IsUniformPPT : ∀ {α β : ℕ → Type} [∀ n, Fintype (α n)] [∀ n, Fintype (β n)],
      (∀ n, α n → FinDist (β n)) → Prop)
    -- Non-uniform PPT predicate on length-indexed randomized maps.
    (IsNonUniformPPT : ∀ {α β : ℕ → Type} [∀ n, Fintype (α n)] [∀ n, Fintype (β n)],
      (∀ n, α n → FinDist (β n)) → Prop)
    -- Deterministic polynomial-time predicate.
    (IsUniformDet : ∀ {α β : ℕ → Type} [∀ n, Fintype (α n)] [∀ n, Fintype (β n)],
      (∀ n, α n → β n) → Prop)
    -- Every uniform PPT algorithm is non-uniform PPT.
    (uniform_to_nonuniform :
      ∀ {α β : ℕ → Type} [∀ n, Fintype (α n)] [∀ n, Fintype (β n)]
        {f : ∀ n, α n → FinDist (β n)}, IsUniformPPT f → IsNonUniformPPT f)
    -- Deterministic poly-time functions are uniform PPT (via `FinDist.pure`).
    (det_to_uniform :
      ∀ {α β : ℕ → Type} [∀ n, Fintype (α n)] [∀ n, Fintype (β n)]
        [∀ n, DecidableEq (β n)] {f : ∀ n, α n → β n},
        IsUniformDet f → IsUniformPPT (fun n a ↦ FinDist.pure (f n a)))
    -- Non-uniform PPT is closed under precomposition with deterministic poly-time maps.
    (nonuniform_precomp :
      ∀ {α β γ : ℕ → Type} [∀ n, Fintype (α n)] [∀ n, Fintype (β n)] [∀ n, Fintype (γ n)]
        {f : ∀ n, α n → β n} {g : ∀ n, β n → FinDist (γ n)},
        IsUniformDet f → IsNonUniformPPT g → IsNonUniformPPT (fun n a ↦ g n (f n a)))
    -- Non-uniform PPT is closed under monadic composition (`bind`).
    (nonuniform_bind :
      ∀ {α β γ : ℕ → Type} [∀ n, Fintype (α n)] [∀ n, Fintype (β n)] [∀ n, Fintype (γ n)]
        {f : ∀ n, α n → FinDist (β n)} {g : ∀ n, α n → β n → FinDist (γ n)},
        IsNonUniformPPT f →
        IsNonUniformPPT (fun n (p : α n × β n) ↦ g n p.1 p.2) →
        IsNonUniformPPT (fun n a ↦ (f n a).bind (g n a)))
    -- Non-uniform PPT is closed under polynomial-length i.i.d. repetition and aggregation.
    (nonuniform_repeat :
      ∀ {α β γ : ℕ → Type} [∀ n, Fintype (α n)] [∀ n, Fintype (β n)] [∀ n, Fintype (γ n)]
        (T : ℕ → ℕ) (_hT : PolyBounded (fun n ↦ (T n : ℝ)))
        (step : ∀ n, α n → FinDist (β n))
        (agg : ∀ n, α n → (Fin (T n) → β n) → γ n)
        [∀ n, DecidableEq (γ n)],
        IsNonUniformPPT step →
        IsUniformDet (fun n (p : α n × (Fin (T n) → β n)) ↦ agg n p.1 p.2) →
        IsNonUniformPPT (fun n a ↦ (FinDist.iid (T n) (step n a)).bind
          (fun v ↦ FinDist.pure (agg n a v))))
    -- Deterministic polynomial-time functions are closed under composition.
    (det_comp :
      ∀ {α β γ : ℕ → Type} [∀ n, Fintype (α n)] [∀ n, Fintype (β n)] [∀ n, Fintype (γ n)]
        {f : ∀ n, α n → β n} {g : ∀ n, β n → γ n},
        IsUniformDet f → IsUniformDet g → IsUniformDet (fun n a ↦ g n (f n a)))
    -- First projection is deterministic polynomial-time.
    (det_fst :
      ∀ {α β : ℕ → Type} [∀ n, Fintype (α n)] [∀ n, Fintype (β n)],
        IsUniformDet (fun n (p : α n × β n) ↦ p.1))
    -- Second projection is deterministic polynomial-time.
    (det_snd :
      ∀ {α β : ℕ → Type} [∀ n, Fintype (α n)] [∀ n, Fintype (β n)],
        IsUniformDet (fun n (p : α n × β n) ↦ p.2))
    -- Pairing two deterministic polynomial-time functions is deterministic polynomial-time.
    (det_pair :
      ∀ {α β γ : ℕ → Type} [∀ n, Fintype (α n)] [∀ n, Fintype (β n)] [∀ n, Fintype (γ n)]
        {f : ∀ n, α n → β n} {g : ∀ n, α n → γ n},
        IsUniformDet f → IsUniformDet g → IsUniformDet (fun n a ↦ (f n a, g n a)))
    -- Selecting the first entry in a polynomial-length list satisfying a `IsUniformDet`
    -- predicate is deterministic polynomial-time.
    (det_first_accept :
      ∀ (T : ℕ → ℕ) {α β : ℕ → Type} [∀ n, Fintype (α n)] [∀ n, Fintype (β n)]
        (pred : ∀ n, α n → β n → Bool) (default : ∀ n, β n),
        PolyBounded (fun n ↦ (T n : ℝ)) →
        IsUniformDet (fun n (p : α n × β n) ↦ pred n p.1 p.2) →
        IsUniformDet (fun n (p : α n × (Fin (T n) → β n)) ↦
          if h : 0 < T n then (List.ofFn p.2).find? (pred n p.1) |>.getD (p.2 ⟨0, h⟩)
          else default n))
    -- Thresholding `countTrue` on a polynomial-length Boolean vector is deterministic poly-time.
    (det_count_any :
      ∀ (T : ℕ → ℕ) {α : ℕ → Type} [∀ n, Fintype (α n)],
        PolyBounded (fun n ↦ (T n : ℝ)) →
        IsUniformDet (fun n (p : α n × (Fin (T n) → Bool)) ↦ decide (1 ≤ countTrue p.2)))
    -- Distinguishers combining `2 * countTrue ≤ 3 * n` with a deterministic poly-time predicate
    -- are deterministic poly-time.
    (det_count_and :
      ∀ (T : ℕ → ℕ) {α : ℕ → Type} [∀ n, Fintype (α n)] (pred : ∀ n, α n → Bool),
        PolyBounded (fun n ↦ (T n : ℝ)) →
        IsUniformDet pred →
        IsUniformDet (fun n (p : α n × (Fin (T n) → Bool)) ↦
          decide (2 * countTrue p.2 ≤ 3 * n) && pred n p.1))
    -- Sampling uniform random bitstrings of polynomial length is uniform PPT.
    (uniform_unif :
      ∀ {α : ℕ → Type} [∀ n, Fintype (α n)] (m : ℕ → ℕ),
        PolyBounded (fun n ↦ (m n : ℝ)) →
        IsUniformPPT (fun n (_ : α n) ↦ FinDist.uniform (BitString (m n))))
    -- Sequential polynomial-length iteration of a non-uniform PPT transition is non-uniform PPT.
    (nonuniform_iter :
      ∀ {α σ : ℕ → Type} [∀ n, Fintype (α n)] [∀ n, Fintype (σ n)] [∀ n, DecidableEq (σ n)]
        (r : ℕ → ℕ) (_hr : PolyBounded (fun n ↦ (r n : ℝ)))
        (step : ∀ n, α n → Fin (r n) → σ n → FinDist (σ n))
        (init : ∀ n, α n → σ n)
        (run : ∀ n, α n → FinDist (σ n)),
        IsNonUniformPPT (fun n (p : α n × Fin (r n) × σ n) ↦ step n p.1 p.2.1 p.2.2) →
        IsUniformDet init →
        (∀ n a, run n a = Fin.foldl (r n)
          (fun acc j ↦ acc.bind (step n a j)) (FinDist.pure (init n a))) →
        IsNonUniformPPT run)
    -- Indexing a polynomial-length vector is deterministic polynomial-time.
    (det_fin_get :
      ∀ {k : ℕ → ℕ} {β : ℕ → Type} [∀ n, Fintype (β n)],
        PolyBounded (fun n ↦ (k n : ℝ)) →
        IsUniformDet (fun n (p : (Fin (k n) → β n) × Fin (k n)) ↦ p.1 p.2))
    -- Updating an entry in a polynomial-length vector is deterministic polynomial-time.
    (det_fin_update :
      ∀ {k : ℕ → ℕ} {β : ℕ → Type} [∀ n, Fintype (β n)],
        PolyBounded (fun n ↦ (k n : ℝ)) →
        IsUniformDet (fun n (p : (Fin (k n) → β n) × Fin (k n) × β n) ↦
          Function.update p.1 p.2.1 p.2.2))
    -- Constant all-`false` vector table is deterministic polynomial-time.
    (det_const_false_vec :
      ∀ {α : ℕ → Type} [∀ n, Fintype (α n)] (k m : ℕ → ℕ),
        PolyBounded (fun n ↦ (k n : ℝ)) →
        PolyBounded (fun n ↦ (m n : ℝ)) →
        IsUniformDet (fun n (_ : α n) (_ : Fin (k n)) (_ : Fin (m n)) ↦ false))
    -- Branching on a `IsUniformDet` Boolean condition preserves `IsUniformDet`.
    (det_if :
      ∀ {α β : ℕ → Type} [∀ n, Fintype (α n)] [∀ n, Fintype (β n)]
        (cond : ∀ n, α n → Bool) {f g : ∀ n, α n → β n},
        IsUniformDet cond → IsUniformDet f → IsUniformDet g →
        IsUniformDet (fun n a ↦ if cond n a then f n a else g n a))
    -- Branching on a `IsUniformDet` Boolean condition preserves `IsNonUniformPPT`.
    (nonuniform_if :
      ∀ {α β : ℕ → Type} [∀ n, Fintype (α n)] [∀ n, Fintype (β n)]
        (cond : ∀ n, α n → Bool) {f g : ∀ n, α n → FinDist (β n)},
        IsUniformDet cond → IsNonUniformPPT f → IsNonUniformPPT g →
        IsNonUniformPPT (fun n a ↦ if cond n a then f n a else g n a))
    -- Comparing two `Fin (k n)` indices is deterministic polynomial-time.
    (det_fin_lt :
      ∀ {k : ℕ → ℕ}, PolyBounded (fun n ↦ (k n : ℝ)) →
        IsUniformDet (fun n (p : Fin (k n) × Fin (k n)) ↦ decide (p.1.1 < p.2.1)))
    -- Tabulating a deterministic polynomial-time function over `Fin (k n)` is `IsUniformDet`.
    (det_fin_tabulate :
      ∀ {k : ℕ → ℕ} {α β : ℕ → Type} [∀ n, Fintype (α n)] [∀ n, Fintype (β n)],
        PolyBounded (fun n ↦ (k n : ℝ)) →
        ∀ {f : ∀ n, α n → Fin (k n) → β n},
        IsUniformDet (fun n (p : α n × Fin (k n)) ↦ f n p.1 p.2) →
        IsUniformDet f)
    -- Checking `bitsToNat v < k n` is deterministic polynomial-time.
    (det_bitsToFin_lt :
      ∀ (k : ℕ → ℕ), PolyBounded (fun n ↦ (k n : ℝ)) →
        IsUniformDet (fun n (v : BitString (Nat.clog 2 (k n))) ↦
          decide ((∑ j : Fin (Nat.clog 2 (k n)), if v j = true then 2 ^ j.1 else 0) < k n)))
    -- Decoding a `Nat.clog 2 (k n)`-bit string to `Fin (k n)` (defaulting to `0`) is
    -- deterministic polynomial-time.
    (det_bitsToFin :
      ∀ (k : ℕ → ℕ) (hk : ∀ n, 1 ≤ k n), PolyBounded (fun n ↦ (k n : ℝ)) →
        IsUniformDet (fun n (v : BitString (Nat.clog 2 (k n))) ↦
          if h : (∑ j : Fin (Nat.clog 2 (k n)), if v j = true then 2 ^ j.1 else 0) < k n
          then (⟨∑ j : Fin (Nat.clog 2 (k n)), if v j = true then 2 ^ j.1 else 0, h⟩ : Fin (k n))
          else ⟨0, hk n⟩))
    -- Constant `false` is deterministic polynomial-time.
    (det_const_false :
      ∀ {α : ℕ → Type} [∀ n, Fintype (α n)],
        IsUniformDet (fun n (_ : α n) ↦ false))
    -- Infinitely-often `P/poly` languages.
    (InIoPpoly : Lang → Prop)
    -- Remark 6 (`rmk:bpppoly-vs-ppoly` / Adleman's theorem): `ioBPP/poly ⊆ ioP/poly`.
    (ioBPPpoly_subset_ioPpoly : ∀ L : Lang,
      (∃ (Alg : ∀ n, BitString n → FinDist Bool), IsNonUniformPPT Alg ∧
        ∃ (a b p : ℕ → ℝ), PolyBounded p ∧ (∀ n, 0 < p n) ∧
          ∀ n₀ : ℕ, ∃ n ≥ n₀,
            (∀ x : BitString n, L n x = true → a n ≤ (Alg n x).prob true) ∧
            (∀ x : BitString n, L n x = false → (Alg n x).prob true ≤ b n) ∧
            1 / p n ≤ a n - b n) →
      InIoPpoly L)
    -- `NP` membership predicate on languages.
    (InNP : Lang → Prop)
    -- `BPP` membership predicate on languages.
    (InBPP : Lang → Prop)

namespace CompModel

/-- Uniform PPT predicate of a computational model `M`. -/
@[expose] def IsUniformPPT (M : CompModel) :
    ∀ {α β : ℕ → Type} [∀ n, Fintype (α n)] [∀ n, Fintype (β n)],
      (∀ n, α n → FinDist (β n)) → Prop :=
  match M with | .mk f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f

/-- Non-uniform PPT predicate of a computational model `M`. -/
@[expose] def IsNonUniformPPT (M : CompModel) :
    ∀ {α β : ℕ → Type} [∀ n, Fintype (α n)] [∀ n, Fintype (β n)],
      (∀ n, α n → FinDist (β n)) → Prop :=
  match M with | .mk _ f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f

/-- Deterministic polynomial-time predicate of a computational model `M`. -/
@[expose] def IsUniformDet (M : CompModel) :
    ∀ {α β : ℕ → Type} [∀ n, Fintype (α n)] [∀ n, Fintype (β n)],
      (∀ n, α n → β n) → Prop :=
  match M with | .mk _ _ f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f

/-- Every uniform PPT algorithm is non-uniform PPT. -/
theorem uniform_to_nonuniform (M : CompModel) :
    ∀ {α β : ℕ → Type} [∀ n, Fintype (α n)] [∀ n, Fintype (β n)]
      {f : ∀ n, α n → FinDist (β n)}, M.IsUniformPPT f → M.IsNonUniformPPT f :=
  match M with | .mk _ _ _ h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => h

/-- Deterministic poly-time functions are uniform PPT (via `FinDist.pure`). -/
theorem det_to_uniform (M : CompModel) :
    ∀ {α β : ℕ → Type} [∀ n, Fintype (α n)] [∀ n, Fintype (β n)]
      [∀ n, DecidableEq (β n)] {f : ∀ n, α n → β n},
      M.IsUniformDet f → M.IsUniformPPT (fun n a ↦ FinDist.pure (f n a)) :=
  match M with | .mk _ _ _ _ h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => h

/-- Non-uniform PPT is closed under precomposition with deterministic poly-time maps. -/
theorem nonuniform_precomp (M : CompModel) :
    ∀ {α β γ : ℕ → Type} [∀ n, Fintype (α n)] [∀ n, Fintype (β n)] [∀ n, Fintype (γ n)]
      {f : ∀ n, α n → β n} {g : ∀ n, β n → FinDist (γ n)},
      M.IsUniformDet f → M.IsNonUniformPPT g → M.IsNonUniformPPT (fun n a ↦ g n (f n a)) :=
  match M with | .mk _ _ _ _ _ h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => h

/-- Non-uniform PPT is closed under monadic composition (`bind`). -/
theorem nonuniform_bind (M : CompModel) :
    ∀ {α β γ : ℕ → Type} [∀ n, Fintype (α n)] [∀ n, Fintype (β n)] [∀ n, Fintype (γ n)]
      {f : ∀ n, α n → FinDist (β n)} {g : ∀ n, α n → β n → FinDist (γ n)},
      M.IsNonUniformPPT f →
      M.IsNonUniformPPT (fun n (p : α n × β n) ↦ g n p.1 p.2) →
      M.IsNonUniformPPT (fun n a ↦ (f n a).bind (g n a)) :=
  match M with | .mk _ _ _ _ _ _ h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => h

/-- Non-uniform PPT is closed under polynomial-length i.i.d. repetition and aggregation. -/
theorem nonuniform_repeat (M : CompModel) :
    ∀ {α β γ : ℕ → Type} [∀ n, Fintype (α n)] [∀ n, Fintype (β n)] [∀ n, Fintype (γ n)]
      (T : ℕ → ℕ) (_hT : PolyBounded (fun n ↦ (T n : ℝ)))
      (step : ∀ n, α n → FinDist (β n))
      (agg : ∀ n, α n → (Fin (T n) → β n) → γ n)
      [∀ n, DecidableEq (γ n)],
      M.IsNonUniformPPT step →
      M.IsUniformDet (fun n (p : α n × (Fin (T n) → β n)) ↦ agg n p.1 p.2) →
      M.IsNonUniformPPT (fun n a ↦ (FinDist.iid (T n) (step n a)).bind
        (fun v ↦ FinDist.pure (agg n a v))) :=
  match M with | .mk _ _ _ _ _ _ _ h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => h

/-- Deterministic polynomial-time functions are closed under composition. -/
theorem det_comp (M : CompModel) :
    ∀ {α β γ : ℕ → Type} [∀ n, Fintype (α n)] [∀ n, Fintype (β n)] [∀ n, Fintype (γ n)]
      {f : ∀ n, α n → β n} {g : ∀ n, β n → γ n},
      M.IsUniformDet f → M.IsUniformDet g → M.IsUniformDet (fun n a ↦ g n (f n a)) :=
  match M with | .mk _ _ _ _ _ _ _ _ h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => h

/-- First projection is deterministic polynomial-time. -/
theorem det_fst (M : CompModel) :
    ∀ {α β : ℕ → Type} [∀ n, Fintype (α n)] [∀ n, Fintype (β n)],
      M.IsUniformDet (fun n (p : α n × β n) ↦ p.1) :=
  match M with | .mk _ _ _ _ _ _ _ _ _ h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => h

/-- Second projection is deterministic polynomial-time. -/
theorem det_snd (M : CompModel) :
    ∀ {α β : ℕ → Type} [∀ n, Fintype (α n)] [∀ n, Fintype (β n)],
      M.IsUniformDet (fun n (p : α n × β n) ↦ p.2) :=
  match M with | .mk _ _ _ _ _ _ _ _ _ _ h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => h

/-- Pairing two deterministic polynomial-time functions is deterministic polynomial-time. -/
theorem det_pair (M : CompModel) :
    ∀ {α β γ : ℕ → Type} [∀ n, Fintype (α n)] [∀ n, Fintype (β n)] [∀ n, Fintype (γ n)]
      {f : ∀ n, α n → β n} {g : ∀ n, α n → γ n},
      M.IsUniformDet f → M.IsUniformDet g → M.IsUniformDet (fun n a ↦ (f n a, g n a)) :=
  match M with | .mk _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => h

/-- Selecting the first entry in a polynomial-length list satisfying a `IsUniformDet`
predicate is deterministic polynomial-time. -/
theorem det_first_accept (M : CompModel) :
    ∀ (T : ℕ → ℕ) {α β : ℕ → Type} [∀ n, Fintype (α n)] [∀ n, Fintype (β n)]
      (pred : ∀ n, α n → β n → Bool) (default : ∀ n, β n),
      PolyBounded (fun n ↦ (T n : ℝ)) →
      M.IsUniformDet (fun n (p : α n × β n) ↦ pred n p.1 p.2) →
      M.IsUniformDet (fun n (p : α n × (Fin (T n) → β n)) ↦
        if h : 0 < T n then (List.ofFn p.2).find? (pred n p.1) |>.getD (p.2 ⟨0, h⟩)
        else default n) :=
  match M with | .mk _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => h

/-- Thresholding `countTrue` on a polynomial-length Boolean vector is deterministic poly-time. -/
theorem det_count_any (M : CompModel) :
    ∀ (T : ℕ → ℕ) {α : ℕ → Type} [∀ n, Fintype (α n)],
      PolyBounded (fun n ↦ (T n : ℝ)) →
      M.IsUniformDet (fun n (p : α n × (Fin (T n) → Bool)) ↦ decide (1 ≤ countTrue p.2)) :=
  match M with | .mk _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => h

/-- Distinguishers combining `2 * countTrue ≤ 3 * n` with a deterministic poly-time predicate
are deterministic poly-time. -/
theorem det_count_and (M : CompModel) :
    ∀ (T : ℕ → ℕ) {α : ℕ → Type} [∀ n, Fintype (α n)] (pred : ∀ n, α n → Bool),
      PolyBounded (fun n ↦ (T n : ℝ)) →
      M.IsUniformDet pred →
      M.IsUniformDet (fun n (p : α n × (Fin (T n) → Bool)) ↦
        decide (2 * countTrue p.2 ≤ 3 * n) && pred n p.1) :=
  match M with | .mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => h

/-- Sampling uniform random bitstrings of polynomial length is uniform PPT. -/
theorem uniform_unif (M : CompModel) :
    ∀ {α : ℕ → Type} [∀ n, Fintype (α n)] (m : ℕ → ℕ),
      PolyBounded (fun n ↦ (m n : ℝ)) →
      M.IsUniformPPT (fun n (_ : α n) ↦ FinDist.uniform (BitString (m n))) :=
  match M with | .mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => h

/-- Sequential polynomial-length iteration of a non-uniform PPT transition is
non-uniform PPT. -/
theorem nonuniform_iter (M : CompModel) :
    ∀ {α σ : ℕ → Type} [∀ n, Fintype (α n)] [∀ n, Fintype (σ n)] [∀ n, DecidableEq (σ n)]
      (r : ℕ → ℕ) (_hr : PolyBounded (fun n ↦ (r n : ℝ)))
      (step : ∀ n, α n → Fin (r n) → σ n → FinDist (σ n))
      (init : ∀ n, α n → σ n)
      (run : ∀ n, α n → FinDist (σ n)),
      M.IsNonUniformPPT (fun n (p : α n × Fin (r n) × σ n) ↦ step n p.1 p.2.1 p.2.2) →
      M.IsUniformDet init →
      (∀ n a, run n a = Fin.foldl (r n)
        (fun acc j ↦ acc.bind (step n a j)) (FinDist.pure (init n a))) →
      M.IsNonUniformPPT run :=
  match M with | .mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ _ _ _ _ _ _ _ _ _ _ => h

/-- Indexing a polynomial-length vector is deterministic polynomial-time. -/
theorem det_fin_get (M : CompModel) :
    ∀ {k : ℕ → ℕ} {β : ℕ → Type} [∀ n, Fintype (β n)],
      PolyBounded (fun n ↦ (k n : ℝ)) →
      M.IsUniformDet (fun n (p : (Fin (k n) → β n) × Fin (k n)) ↦ p.1 p.2) :=
  match M with | .mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ _ _ _ _ _ _ _ _ _ => h

/-- Updating an entry in a polynomial-length vector is deterministic polynomial-time. -/
theorem det_fin_update (M : CompModel) :
    ∀ {k : ℕ → ℕ} {β : ℕ → Type} [∀ n, Fintype (β n)],
      PolyBounded (fun n ↦ (k n : ℝ)) →
      M.IsUniformDet (fun n (p : (Fin (k n) → β n) × Fin (k n) × β n) ↦
        Function.update p.1 p.2.1 p.2.2) :=
  match M with | .mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ _ _ _ _ _ _ _ _ => h

/-- Constant all-`false` vector table is deterministic polynomial-time. -/
theorem det_const_false_vec (M : CompModel) :
    ∀ {α : ℕ → Type} [∀ n, Fintype (α n)] (k m : ℕ → ℕ),
      PolyBounded (fun n ↦ (k n : ℝ)) →
      PolyBounded (fun n ↦ (m n : ℝ)) →
      M.IsUniformDet (fun n (_ : α n) (_ : Fin (k n)) (_ : Fin (m n)) ↦ false) :=
  match M with | .mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ _ _ _ _ _ _ _ => h

/-- Branching on a `IsUniformDet` Boolean condition preserves `IsUniformDet`. -/
theorem det_if (M : CompModel) :
    ∀ {α β : ℕ → Type} [∀ n, Fintype (α n)] [∀ n, Fintype (β n)]
      (cond : ∀ n, α n → Bool) {f g : ∀ n, α n → β n},
      M.IsUniformDet cond → M.IsUniformDet f → M.IsUniformDet g →
      M.IsUniformDet (fun n a ↦ if cond n a then f n a else g n a) :=
  match M with | .mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ _ _ _ _ _ _ => h

/-- Branching on a `IsUniformDet` Boolean condition preserves `IsNonUniformPPT`. -/
theorem nonuniform_if (M : CompModel) :
    ∀ {α β : ℕ → Type} [∀ n, Fintype (α n)] [∀ n, Fintype (β n)]
      (cond : ∀ n, α n → Bool) {f g : ∀ n, α n → FinDist (β n)},
      M.IsUniformDet cond → M.IsNonUniformPPT f → M.IsNonUniformPPT g →
      M.IsNonUniformPPT (fun n a ↦ if cond n a then f n a else g n a) :=
  match M with | .mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ _ _ _ _ _ => h

/-- Comparing two `Fin (k n)` indices is deterministic polynomial-time. -/
theorem det_fin_lt (M : CompModel) :
    ∀ {k : ℕ → ℕ}, PolyBounded (fun n ↦ (k n : ℝ)) →
      M.IsUniformDet (fun n (p : Fin (k n) × Fin (k n)) ↦ decide (p.1.1 < p.2.1)) :=
  match M with | .mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ _ _ _ _ => h

/-- Tabulating a deterministic polynomial-time function over `Fin (k n)` is `IsUniformDet`. -/
theorem det_fin_tabulate (M : CompModel) :
    ∀ {k : ℕ → ℕ} {α β : ℕ → Type} [∀ n, Fintype (α n)] [∀ n, Fintype (β n)],
      PolyBounded (fun n ↦ (k n : ℝ)) →
      ∀ {f : ∀ n, α n → Fin (k n) → β n},
      M.IsUniformDet (fun n (p : α n × Fin (k n)) ↦ f n p.1 p.2) →
      M.IsUniformDet f :=
  match M with | .mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ _ _ _ => h

/-- Checking `bitsToNat v < k n` is deterministic polynomial-time. -/
theorem det_bitsToFin_lt (M : CompModel) :
    ∀ (k : ℕ → ℕ), PolyBounded (fun n ↦ (k n : ℝ)) →
      M.IsUniformDet (fun n (v : BitString (Nat.clog 2 (k n))) ↦
        decide ((∑ j : Fin (Nat.clog 2 (k n)), if v j = true then 2 ^ j.1 else 0) < k n)) :=
  match M with | .mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ _ _ => h

/-- Decoding a `Nat.clog 2 (k n)`-bit string to `Fin (k n)` (defaulting to `0`) is
deterministic polynomial-time. -/
theorem det_bitsToFin (M : CompModel) :
    ∀ (k : ℕ → ℕ) (hk : ∀ n, 1 ≤ k n), PolyBounded (fun n ↦ (k n : ℝ)) →
      M.IsUniformDet (fun n (v : BitString (Nat.clog 2 (k n))) ↦
        if h : (∑ j : Fin (Nat.clog 2 (k n)), if v j = true then 2 ^ j.1 else 0) < k n
        then (⟨∑ j : Fin (Nat.clog 2 (k n)), if v j = true then 2 ^ j.1 else 0, h⟩ : Fin (k n))
        else ⟨0, hk n⟩) :=
  match M with | .mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ _ => h

/-- Constant `false` is deterministic polynomial-time. -/
theorem det_const_false (M : CompModel) :
    ∀ {α : ℕ → Type} [∀ n, Fintype (α n)],
      M.IsUniformDet (fun n (_ : α n) ↦ false) :=
  match M with | .mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ => h

/-- Infinitely-often `P/poly` languages of a computational model `M`. -/
@[expose] def InIoPpoly (M : CompModel) : Lang → Prop :=
  match M with | .mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f _ _ _ => f

/-- Remark 6 (`rmk:bpppoly-vs-ppoly` / Adleman's theorem): `ioBPP/poly ⊆ ioP/poly`. -/
theorem ioBPPpoly_subset_ioPpoly (M : CompModel) : ∀ L : Lang,
    (∃ (Alg : ∀ n, BitString n → FinDist Bool), M.IsNonUniformPPT Alg ∧
      ∃ (a b p : ℕ → ℝ), PolyBounded p ∧ (∀ n, 0 < p n) ∧
        ∀ n₀ : ℕ, ∃ n ≥ n₀,
          (∀ x : BitString n, L n x = true → a n ≤ (Alg n x).prob true) ∧
          (∀ x : BitString n, L n x = false → (Alg n x).prob true ≤ b n) ∧
          1 / p n ≤ a n - b n) →
    M.InIoPpoly L :=
  match M with | .mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ => h

/-- `NP` membership predicate of a computational model `M`. -/
@[expose] def InNP (M : CompModel) : Lang → Prop :=
  match M with | .mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f _ => f

/-- `BPP` membership predicate of a computational model `M`. -/
@[expose] def InBPP (M : CompModel) : Lang → Prop :=
  match M with | .mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f => f

end CompModel

/-- Auxiliary-input sampler `M(x; r)` from `m_i(n)` random bits to `m_o(n)` output bits. -/
structure Sampler (M : CompModel) where
  /-- Input randomness length `m_i(n)`. -/
  mIn : ℕ → ℕ
  /-- Output length `m_o(n)`. -/
  mOut : ℕ → ℕ
  /-- `m_i` is polynomially bounded. -/
  hmIn : PolyBounded (fun n ↦ (mIn n : ℝ))
  /-- `m_o` is polynomially bounded. -/
  hmOut : PolyBounded (fun n ↦ (mOut n : ℝ))
  /-- Deterministic evaluation `M(x; r)`. -/
  eval : ∀ n, BitString n → BitString (mIn n) → BitString (mOut n)
  /-- `M` is uniformly polynomial-time computable. -/
  isUniform : M.IsUniformDet (fun n (p : BitString n × BitString (mIn n)) ↦ eval n p.1 p.2)

/-- Joint distribution `(r, M(x; r))` for `r ← {0, 1}^{m_i(n)}`. -/
@[expose] noncomputable def samplerRealPair {M : CompModel} (S : Sampler M) (n : ℕ)
    (x : BitString n) :
    FinDist (BitString (S.mIn n) × BitString (S.mOut n)) :=
  (FinDist.uniform (BitString (S.mIn n))).bind fun r ↦
    FinDist.pure (r, S.eval n x r)

/-- Joint distribution `(N(x, M(x; r)), M(x; r))` for an extrapolator `N`. -/
@[expose] noncomputable def samplerExtrapPair {M : CompModel} (S : Sampler M)
    (N : ∀ n, BitString n → BitString (S.mOut n) → FinDist (BitString (S.mIn n)))
    (n : ℕ) (x : BitString n) :
    FinDist (BitString (S.mIn n) × BitString (S.mOut n)) :=
  (FinDist.uniform (BitString (S.mIn n))).bind fun r ↦
    let y := S.eval n x r
    (N n x y).bind fun r' ↦ FinDist.pure (r', y)

/-- Infinitely-Often Universal Extrapolation (`io-UE`, Definition `def:io-ue`) for `Σ = {0, 1}`. -/
@[expose] def IoUE (M : CompModel) : Prop :=
  ∀ (S : Sampler M) (p : ℕ → ℝ), PolyBounded p → (∀ n, 0 < p n) →
    ∃ N : ∀ n, BitString n → BitString (S.mOut n) → FinDist (BitString (S.mIn n)),
      M.IsNonUniformPPT (fun n (q : BitString n × BitString (S.mOut n)) ↦ N n q.1 q.2) ∧
      ∀ n₀ : ℕ, ∃ n ≥ n₀, ∀ x : BitString n,
        statDist (samplerRealPair S n x) (samplerExtrapPair S N n x) ≤ 1 / p n

/-- Cleanly formulated `IsAiOWF` predicate (Definition `def:owf`, `Σ = {0, 1}`). -/
@[expose] def IsAiOWF (M : CompModel) (mIn mOut : ℕ → ℕ)
    (eval : ∀ n, BitString n → BitString (mIn n) → BitString (mOut n)) : Prop :=
  PolyBounded (fun n ↦ (mIn n : ℝ)) ∧
  PolyBounded (fun n ↦ (mOut n : ℝ)) ∧
  M.IsUniformDet (fun n (p : BitString n × BitString (mIn n)) ↦ eval n p.1 p.2) ∧
  ∀ A : ∀ n, BitString n → BitString (mOut n) → FinDist (BitString (mIn n)),
    M.IsNonUniformPPT (fun n (p : BitString n × BitString (mOut n)) ↦ A n p.1 p.2) →
    ∀ p : ℕ → ℝ, PolyBounded p → (∀ n, 0 < p n) →
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ x : BitString n,
        eventProb ((FinDist.uniform (BitString (mIn n))).bind fun r ↦
            (A n x (eval n x r)).bind fun r' ↦
              FinDist.pure (decide (eval n x r' = eval n x r)))
          id ≤ 1 / p n

/-- Existence of auxiliary-input one-way functions (`Σ = {0, 1}`). -/
@[expose] def AiOWFExists (M : CompModel) : Prop :=
  ∃ (mIn mOut : ℕ → ℕ) (eval : ∀ n, BitString n → BitString (mIn n) → BitString (mOut n)),
    IsAiOWF M mIn mOut eval

/-- Standard one-way function predicate (Definition `def:owf`, `Σ = {1}`). -/
@[expose] def IsOWF (M : CompModel) (mIn mOut : ℕ → ℕ)
    (eval : ∀ n, BitString (mIn n) → BitString (mOut n)) : Prop :=
  PolyBounded (fun n ↦ (mIn n : ℝ)) ∧
  PolyBounded (fun n ↦ (mOut n : ℝ)) ∧
  M.IsUniformDet eval ∧
  ∀ A : ∀ n, BitString (mOut n) → FinDist (BitString (mIn n)),
    M.IsNonUniformPPT A →
    ∀ p : ℕ → ℝ, PolyBounded p → (∀ n, 0 < p n) →
      ∃ n₀ : ℕ, ∀ n ≥ n₀,
        eventProb ((FinDist.uniform (BitString (mIn n))).bind fun r ↦
            (A n (eval n r)).bind fun r' ↦
              FinDist.pure (decide (eval n r' = eval n r)))
          id ≤ 1 / p n

/-- Existence of standard one-way functions (`Σ = {1}`). -/
@[expose] def OWFExists (M : CompModel) : Prop :=
  ∃ (mIn mOut : ℕ → ℕ) (eval : ∀ n, BitString (mIn n) → BitString (mOut n)),
    IsOWF M mIn mOut eval

/-- Decision-to-inversion reduction for `L` (Definition `def:dti-reduction`). -/
@[expose] def HasDTIReduction (M : CompModel) (L : Lang) : Prop :=
  ∃ (mIn mOut : ℕ → ℕ)
    (f : ∀ n, BitString n → BitString (mIn n) → BitString (mOut n))
    (R : (∀ n, BitString n → BitString (mOut n) → FinDist (BitString (mIn n))) →
      ∀ n, BitString n → FinDist Bool)
    (p : ℕ → ℝ),
    PolyBounded (fun n ↦ (mIn n : ℝ)) ∧
    PolyBounded (fun n ↦ (mOut n : ℝ)) ∧
    PolyBounded p ∧ (∀ n, 0 < p n) ∧
    (∀ A, M.IsNonUniformPPT (fun n (q : BitString n × BitString (mOut n)) ↦ A n q.1 q.2) →
      M.IsNonUniformPPT (R A)) ∧
    ∀ (A : ∀ n, BitString n → BitString (mOut n) → FinDist (BitString (mIn n))),
      M.IsNonUniformPPT (fun n (q : BitString n × BitString (mOut n)) ↦ A n q.1 q.2) →
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ x : BitString n,
        (1 / p n ≤ eventProb ((FinDist.uniform (BitString (mIn n))).bind fun r ↦
            (A n x (f n x r)).bind fun r' ↦
              FinDist.pure (decide (f n x r' = f n x r))) id) →
        1 - 1 / p n ≤ eventProb (R A n x) (fun b ↦ decide (b = L n x))

/-- External complexity-theoretic bridges from `[ImpLev]` (Theorem 6) and `[LMP]`
(Lemmas 1 and 2). -/
structure CryptoBridges (M : CompModel) where
  /-- Theorem 6 (`[ImpLev]`): `¬ AiOWFExists M → IoUE M`. -/
  impLev_ioue : ¬ AiOWFExists M → IoUE M
  /-- `[LMP]` Lemmas 1 & 2: `AiOWFExists M → (∀ L ∈ NP, HasDTIReduction M L) → OWFExists M`. -/
  lmp_aiowf_dti_to_owf :
    AiOWFExists M → (∀ L : Lang, M.InNP L → HasDTIReduction M L) → OWFExists M

end Papers.arxiv_2602_17651

end
