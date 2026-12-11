# Formalization of `arXiv:2611.15369v1`: *Combinatorial results for semigroups of order-preserving mappings*

Standalone Lean 4 formalization of the exact (finite) combinatorics of Peter M. Higgins'
*Combinatorial results for semigroups of order-preserving mappings* (`arXiv:2611.15369v1`;
originally Math. Proc. Camb. Phil. Soc. 113 (1993)). Here `𝒪_n` is the semigroup of
order-preserving self-maps of `X_n = {1, …, n}` (`Fin n`), and `𝒞_n ⊆ 𝒪_n` is the subsemigroup
of decreasing ones (`iα ≤ i`). The formalization covers:

- **Orbits (Proposition 1.5).** Every periodic point of an order-preserving map of a finite
  chain is fixed, every orbit is convex, and each orbit contains exactly one fixed point, so the
  number of orbits (components) equals the number of fixed points.
- **Counting (Sections 1–2).** There are `C(r + n - 1, r)` order-preserving maps from an
  `r`-chain into `X_n`, and `|𝒪_n| = C(2n - 1, n - 1)` (Result 1.2).
- **Decreasing maps (Section 3).** `|𝒞_n| = C_n` (Theorem 3.1), via the paper's partition of
  `𝒞_n` by the last fixed point (its proof of Result 1.4); `𝒞_n` has `C_{n-1}` indecomposable
  members, a proportion `(n + 1)/(2(2n - 1))` (Proposition 3.2); and the mean number of orbits
  of a member of `𝒞_n` is `3n/(n + 2)` (Proposition 3.3).
- **The mode in Theorem 3.12.** The recurrence (3.18) and criterion (3.19) for the formula
  (3.13), the corrected location of the mode, and a counterexample to the stated location.

## Source & Attribution

- **Title**: *Combinatorial results for semigroups of order-preserving mappings*
- **Author(s)**: Peter M. Higgins
- **Copyright**: Copyright © 2026 Peter M. Higgins (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2611.15369> (`arXiv:2611.15369v1`); Math. Proc. Camb.
  Phil. Soc. (1993), 113, 281-296
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (<https://creativecommons.org/licenses/by/4.0/>, legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. They include a
  statement repair, documented below under Formalization Notes. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope

This is a **partial** formalization. The following are **out of scope**:

- the probabilistic and asymptotic results: Lemma 2.1 (mean and variance of the rank),
  Theorem 2.5 (`lim E(Z_k) = 1/(1+k)`), the Wallis-product asymptotics of Theorem 2.11, the
  limiting distribution and convergence in moments in Theorem 3.8 and Lemma 3.11, and the
  asymptotic `p(n, k) ∼ 2k/n` in Theorem 3.12;
- the ballot/reflection-principle arguments (Result 1.3, Theorem 2.12) and the closed forms
  that rest on them: `E(Z_n) = 4^{n-1}/C(2n-1, n-1)` (Theorem 2.11), Lemma 3.4, the
  distribution (3.9) and Lemma 3.15. In particular, formula (3.13) itself is **not**
  formalized; Theorem 3.12's mode statement is analysed as a statement about (3.13);
- the bijection with binary trees, the idempotents of `𝒞_n`, and Results 1.1 (cited
  binomial identities).

Theorem 3.1 is proved through the paper's own partition of `𝒞_n` by the last fixed point
(used there for Result 1.4) together with a bijection between indecomposable members of
`𝒞_{m+1}` and `𝒞_m`, instead of the ballot argument.

## Main Results

| Source Result | Lean Declaration |
| :--- | :--- |
| `𝒪_n`, `𝒞_n` | `Papers.arxiv_2611_15369.orderPres`, `Papers.arxiv_2611_15369.decOrderPres` |
| Orbits and their number | `Papers.arxiv_2611_15369.OrbitRel`, `Papers.arxiv_2611_15369.numOrbits` |
| Proposition 1.5 (cycles are fixed points) | `Papers.arxiv_2611_15369.prop_1_5_cycles` |
| Proposition 1.5 (orbits are convex) | `Papers.arxiv_2611_15369.prop_1_5_convex` |
| Orbits ↔ fixed points (Proposition 1.5, Remark) | `Papers.arxiv_2611_15369.existsUnique_fixedPt_orbitRel`, `Papers.arxiv_2611_15369.numOrbits_eq_card_fixedPoints` |
| Order-preserving maps `S_r → X_n` (Section 2) | `Papers.arxiv_2611_15369.card_monotone_fin` |
| Result 1.2 | `Papers.arxiv_2611_15369.result_1_2` |
| Proof of Result 1.4 (partition of `𝒞_n`) | `Papers.arxiv_2611_15369.card_decOrderPres_succ` |
| Theorem 3.1 | `Papers.arxiv_2611_15369.theorem_3_1` |
| Proposition 3.2 | `Papers.arxiv_2611_15369.card_indecomposable_decOrderPres`, `Papers.arxiv_2611_15369.prop_3_2` |
| Proposition 3.3 | `Papers.arxiv_2611_15369.sum_numOrbits_decOrderPres`, `Papers.arxiv_2611_15369.prop_3_3` |
| (3.13) (definition), (3.18), (3.19) | `Papers.arxiv_2611_15369.pO`, `Papers.arxiv_2611_15369.pO_succ`, `Papers.arxiv_2611_15369.pO_lt_pO_succ_iff`, `Papers.arxiv_2611_15369.pO_succ_le_pO_iff` |
| Theorem 3.12 (mode), repaired | `Papers.arxiv_2611_15369.theorem_3_12_mode` |
| Theorem 3.12 (mode), counterexample | `Papers.arxiv_2611_15369.theorem_3_12_mode_counterexample` |

Non-vacuity witnesses are in `Papers/arxiv_2611_15369/NonVacuity.lean`.

## Formalization Notes

1. **The mode in Theorem 3.12 is off by one.** Theorem 3.12 states that the distribution
   (3.13) has a unique mode at `⌊(√(1+2n) - 1)/2⌋` unless `1 + 2n` is a perfect square. By
   (3.18), `p(n, k+1) > p(n, k)` iff `2k(k+1) < n` (3.19), i.e. iff `k < x` with
   `x = (√(1+2n) - 1)/2`. So `p(n, ·)` increases up to `⌊x⌋ + 1` when `x` is not an integer,
   and the unique mode is `⌊x⌋ + 1 = ⌊(√(1+2n) + 1)/2⌋`. For example, for `n = 5`:
   `1 + 2n = 11` is not a square and `⌊(√11 - 1)/2⌋ = 1`, but
   `p(5, 1) = 1/3 < p(5, 2) = 8/21` (`theorem_3_12_mode_counterexample`). For `n = 2, 3` the
   stated mode is `0`, which is not even a possible orbit number. The bimodal case (`1 + 2n` a
   perfect square, modes `x` and `x + 1`) is stated correctly. The repaired statement
   (`theorem_3_12_mode`) says that `p(n, ·)` increases strictly up to, and is maximal at, the
   least `m` with `n ≤ 2m(m+1)`.
2. **Base point.** Maps are on `Fin n = {0, …, n-1}` rather than `{1, …, n}`; "decreasing"
   reads `f i ≤ i` in both.
3. **Indecomposability.** "Indecomposable" (one component) is formalized as
   `numOrbits f = 1`, with orbits defined exactly as in the paper
   (`i α^r = j α^s` for some `r, s ≥ 1`); `numOrbits` is the number of classes of this
   equivalence relation.

All declarations are `sorry`-free and depend only on the standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
