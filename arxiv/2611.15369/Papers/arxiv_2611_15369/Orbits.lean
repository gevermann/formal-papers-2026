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

public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Setoid.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Iterate
import Mathlib.Data.Fintype.Order

/-!
# Orbits of order-preserving maps (Proposition 1.5)

Section 1 of Higgins, *Combinatorial results for semigroups of order-preserving mappings*
(`main.tex:268–312`).

For a map `α : X → X` the *orbit* of `i` is `{j : i α^r = j α^s for some r, s ≥ 1}`; the orbits
are the components of the functional digraph of `α`. We work with an arbitrary finite linear
order `X` (the paper's `X_n = {1, …, n}` is `Fin n`).

## Main declarations

- `orbitSetoid`: the orbit relation; `numOrbits α` is the number of orbits (components).
- `iterate_card_isFixedPt`: for monotone `α`, `α^{|X|}(i)` is a fixed point.
- `prop_1_5_cycles`: **Proposition 1.5 (cycles).** Every periodic point of an order-preserving
  map is a fixed point.
- `prop_1_5_convex`: **Proposition 1.5 (convexity).** Every orbit is convex.
- `numOrbits_eq_card_fixedPoints`: the number of orbits equals the number of fixed points.
-/

public section

open Function

namespace Papers.arxiv_2611_15369

variable {X : Type*}

/-- The orbit relation of `α`: `i ∼ j` iff `i α^r = j α^s` for some `r, s ≥ 1`. -/
def OrbitRel (α : X → X) (i j : X) : Prop :=
  ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ α^[r] i = α^[s] j

theorem orbitRel_iff {α : X → X} {i j : X} :
    OrbitRel α i j ↔ ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ α^[r] i = α^[s] j := Iff.rfl

theorem orbitRel_equivalence (α : X → X) : Equivalence (OrbitRel α) where
  refl _ := ⟨1, 1, one_pos, one_pos, rfl⟩
  symm := fun ⟨r, s, hr, hs, h⟩ ↦ ⟨s, r, hs, hr, h.symm⟩
  trans := by
    rintro i j k ⟨r, s, hr, hs, h⟩ ⟨t, u, ht, hu, h'⟩
    refine ⟨r + t, s + u, by omega, by omega, ?_⟩
    calc α^[r + t] i = α^[t] (α^[r] i) := by rw [add_comm, iterate_add_apply]
      _ = α^[t] (α^[s] j) := by rw [h]
      _ = α^[s] (α^[t] j) := by rw [← iterate_add_apply, add_comm, iterate_add_apply]
      _ = α^[s] (α^[u] k) := by rw [h']
      _ = α^[s + u] k := by rw [iterate_add_apply]

/-- The orbit setoid of `α`. -/
def orbitSetoid (α : X → X) : Setoid X := ⟨OrbitRel α, orbitRel_equivalence α⟩

/-- The number of orbits (components of the functional digraph) of `α`. -/
noncomputable def numOrbits (α : X → X) : ℕ := Nat.card (Quotient (orbitSetoid α))

theorem numOrbits_def (α : X → X) : numOrbits α = Nat.card (Quotient (orbitSetoid α)) := by
  rw [numOrbits]

variable [LinearOrder X] [Fintype X]

omit [Fintype X] in
theorem iterate_card_isFixedPt_aux [Fintype X] {α : X → X} (hα : Monotone α) {x : X}
    (hx : x ≤ α x) : α (α^[Fintype.card X] x) = α^[Fintype.card X] x := by
  set N := Fintype.card X
  by_contra hne
  have hmono : Monotone fun k ↦ α^[k] x := hα.monotone_iterate_of_le_map hx
  have hstep : ∀ k ≤ N, α^[k] x < α^[k + 1] x := by
    intro k hk
    refine lt_of_le_of_ne (hmono (Nat.le_succ k)) fun heq ↦ hne ?_
    have hfix : α (α^[k] x) = α^[k] x := by
      rw [← iterate_succ_apply' α k x]; exact heq.symm
    have : ∀ j, α^[j + k] x = α^[k] x := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => rw [show j + 1 + k = (j + k) + 1 by omega, iterate_succ_apply', ih, hfix]
    have hN : α^[N] x = α^[k] x := by
      rw [show N = (N - k) + k by omega]; exact this _
    rw [hN, hfix]
  have hinj : Set.InjOn (fun k ↦ α^[k] x) (Finset.range (N + 1) : Set ℕ) := by
    intro k hk l hl hkl
    simp only [Finset.coe_range, Set.mem_Iio] at hk hl
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with h | h
    · exact (lt_of_lt_of_le (hstep k (by omega)) (hmono (Nat.succ_le_of_lt h))).ne hkl
    · exact (lt_of_lt_of_le (hstep l (by omega)) (hmono (Nat.succ_le_of_lt h))).ne hkl.symm
  have := Finset.card_le_card_of_injOn _ (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
  rw [Finset.card_range, Finset.card_univ] at this
  omega

/-- For an order-preserving `α`, `α^{|X|}(x)` is a fixed point. -/
theorem iterate_card_isFixedPt {α : X → X} (hα : Monotone α) (x : X) :
    α (α^[Fintype.card X] x) = α^[Fintype.card X] x := by
  rcases le_total x (α x) with hx | hx
  · exact iterate_card_isFixedPt_aux hα hx
  · exact iterate_card_isFixedPt_aux (X := Xᵒᵈ) (α := α) hα.dual hx

omit [Fintype X] in
/-- **Proposition 1.5 (cycles).** Every periodic point of an order-preserving map is a fixed
point: the cycles of its functional digraph are trivial. -/
theorem prop_1_5_cycles [Finite X] {α : X → X} (hα : Monotone α) {i : X} {r : ℕ} (hr : 0 < r)
    (h : α^[r] i = i) : α i = i := by
  cases nonempty_fintype X
  have hper : ∀ m, α^[r * m] i = i := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, iterate_add_apply, h, ih]
  set N := Fintype.card X
  have hfix := iterate_card_isFixedPt hα i
  have : α^[r * N] i = α^[N] i := by
    rw [show r * N = (r * N - N) + N by
      have : N ≤ r * N := Nat.le_mul_of_pos_left N hr
      omega, iterate_add_apply, iterate_fixed hfix]
  rw [hper] at this
  rw [this]
  exact hfix

/-- For order-preserving `α`, `i ∼ j` iff `i` and `j` flow to the same fixed point. -/
theorem orbitRel_iff_iterate_card {α : X → X} (hα : Monotone α) {i j : X} :
    OrbitRel α i j ↔ α^[Fintype.card X] i = α^[Fintype.card X] j := by
  set N := Fintype.card X
  have hN : 0 < N := Fintype.card_pos_iff.mpr ⟨i⟩
  constructor
  · rintro ⟨r, s, -, -, h⟩
    have hi : α^[N + r] i = α^[N] i := by
      rw [add_comm, iterate_add_apply, iterate_fixed (iterate_card_isFixedPt hα i)]
    have hj : α^[N + s] j = α^[N] j := by
      rw [add_comm, iterate_add_apply, iterate_fixed (iterate_card_isFixedPt hα j)]
    rw [← hi, ← hj, iterate_add_apply, h, ← iterate_add_apply]
  · intro h
    exact ⟨N, N, hN, hN, h⟩

omit [Fintype X] in
/-- **Proposition 1.5 (convexity).** Each orbit of an order-preserving map is convex. -/
theorem prop_1_5_convex [Finite X] {α : X → X} (hα : Monotone α) {a b c : X}
    (hab : OrbitRel α a b) (hac : a ≤ c) (hcb : c ≤ b) : OrbitRel α a c := by
  cases nonempty_fintype X
  rw [orbitRel_iff_iterate_card hα] at hab ⊢
  have hm : Monotone α^[Fintype.card X] := hα.iterate _
  exact le_antisymm (hm hac) (hab ▸ hm hcb)

omit [Fintype X] in
/-- Each orbit of an order-preserving map contains exactly one fixed point. -/
theorem existsUnique_fixedPt_orbitRel [Finite X] {α : X → X} (hα : Monotone α) (i : X) :
    ∃! p, α p = p ∧ OrbitRel α i p := by
  cases nonempty_fintype X
  refine ⟨α^[Fintype.card X] i, ⟨iterate_card_isFixedPt hα i, ?_⟩, ?_⟩
  · rw [orbitRel_iff_iterate_card hα, iterate_fixed (iterate_card_isFixedPt hα i)]
  · rintro p ⟨hp, hip⟩
    rw [orbitRel_iff_iterate_card hα, iterate_fixed hp] at hip
    exact hip.symm

/-- The number of orbits of an order-preserving map equals its number of fixed points. -/
theorem numOrbits_eq_card_fixedPoints [DecidableEq X] {α : X → X} (hα : Monotone α) :
    numOrbits α = Fintype.card {p // α p = p} := by
  rw [numOrbits_def, ← Nat.card_eq_fintype_card]
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun p ↦ Quotient.mk (orbitSetoid α) p.val) ⟨?_, ?_⟩)
  · rintro ⟨p, hp⟩ ⟨q, hq⟩ h
    have h' : OrbitRel α p q := Quotient.exact h
    rw [orbitRel_iff_iterate_card hα, iterate_fixed hp, iterate_fixed hq] at h'
    exact Subtype.ext h'
  · intro x
    induction x using Quotient.inductionOn with
    | h i =>
      refine ⟨⟨α^[Fintype.card X] i, iterate_card_isFixedPt hα i⟩, Quotient.sound ?_⟩
      -- `(orbitSetoid α).r` is definitionally `OrbitRel α`.
      change OrbitRel α _ i
      rw [orbitRel_iff_iterate_card hα, iterate_fixed (iterate_card_isFixedPt hα i)]

end Papers.arxiv_2611_15369
