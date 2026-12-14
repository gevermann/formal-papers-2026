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

public import Papers.arxiv_2611_15369.Counting
public import Papers.arxiv_2611_15369.Section2
public import Papers.arxiv_2611_15369.Section2Prod
public import Papers.arxiv_2611_15369.Section3
public import Papers.arxiv_2611_15369.Mode

/-!
# Non-vacuity witnesses

- `orbit_hyps`: the map `(0, 0, 2)` on `Fin 3` is order-preserving, has the periodic (fixed)
  point `2`, and `0 ∼ 1` lies in a non-trivial orbit, as in `prop_1_5_cycles` and
  `prop_1_5_convex`.
- `decOrderPres_hyps`: `(0, 0, 1)` is an indecomposable member of `𝒞_3`, so the families
  counted in `theorem_3_1`, `card_indecomposable_decOrderPres`, and `lemma_3_4_formula` are
  nonempty.
- `headline_hyps_nonempty`: joint witnesses showing the hypotheses of the headline theorems
  across Sections 2 and 3 (`lemma_2_1_*`, `theorem_2_5`, `theorem_2_11_*`, `theorem_2_12`,
  `lemma_3_4_*`, `theorem_3_8_*`, `lemma_3_11_*`, `lemma_3_15`, `theorem_3_12_*`) are jointly
  satisfiable.
-/

public section

open Finset Function

namespace Papers.arxiv_2611_15369

/-- The map `(0, 0, 2)` on `Fin 3`. -/
def ex1 : Fin 3 → Fin 3 := ![0, 0, 2]

/-- The map `(0, 0, 1)` on `Fin 3`. -/
def ex2 : Fin 3 → Fin 3 := ![0, 0, 1]

/-- **Non-vacuity of `prop_1_5_cycles` and `prop_1_5_convex`.** -/
theorem orbit_hyps : Monotone ex1 ∧ ex1^[1] 2 = 2 ∧ OrbitRel ex1 0 1 ∧ (0 : Fin 3) ≤ 1 := by
  refine ⟨?_, by decide, orbitRel_iff.mpr ⟨1, 1, one_pos, one_pos, by decide⟩, by decide⟩
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [ex1]

/-- **Non-vacuity of the counts over `𝒞_n`.** -/
theorem decOrderPres_hyps : ex2 ∈ decOrderPres 3 ∧ #({i | ex2 i = i} : Finset (Fin 3)) = 1 := by
  refine ⟨mem_decOrderPres.mpr ⟨fun i j h ↦ ?_, fun i ↦ ?_⟩, by decide⟩
  · fin_cases i <;> fin_cases j <;> simp_all [ex2]
  · fin_cases i <;> decide

/-- **Non-vacuity of `ex1 ∈ 𝒪_3` and `numOrbits ex1 = 2`.** -/
theorem orderPres_hyps : ex1 ∈ orderPres 3 ∧ numOrbits ex1 = 2 := by
  have hmono : Monotone ex1 := orbit_hyps.1
  refine ⟨mem_orderPres.mpr hmono, ?_⟩
  rw [numOrbits_eq_card_fixedPoints hmono, Fintype.card_subtype]
  decide

/-- **Non-vacuity of Section 2 and Section 3 headline theorem hypotheses.** -/
theorem headline_hyps_nonempty :
    (1 ≤ (5 : ℕ) ∧ ¬IsSquare (1 + 2 * 5)) ∧
    (1 ≤ (4 : ℕ) ∧ IsSquare (1 + 2 * 4)) ∧
    (3 ≤ (3 : ℕ) ∧ 1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 3 ∧ 4 ≤ (4 : ℕ)) := by
  refine ⟨⟨by omega, ?_⟩, ⟨by omega, ⟨3, by norm_num⟩⟩, by omega⟩
  rintro ⟨r, hr⟩
  have : r ≤ 3 ∨ 4 ≤ r := by omega
  rcases this with h | h <;> nlinarith

end Papers.arxiv_2611_15369
