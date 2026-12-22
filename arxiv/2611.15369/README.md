# Formalization of `arXiv:2611.15369v1`: *Combinatorial results for semigroups of order-preserving mappings*

Standalone Lean 4 formalization of Peter M. Higgins' *Combinatorial results for semigroups of
order-preserving mappings* (`arXiv:2611.15369v1`; originally Math. Proc. Camb. Phil. Soc. 113
(1993), 281–296). Here `𝒪_n` is the semigroup of order-preserving self-maps of
`X_n = {1, …, n}` (`Fin n`), and `𝒞_n ⊆ 𝒪_n` is the subsemigroup of decreasing ones (`iα ≤ i`).
The formalization covers Sections 1–3:

- **Preliminaries & Orbits (Section 1).** Binomial identities (Results 1.1(i)–(ii)), `|𝒪_n| =
  C(2n - 1, n - 1)` (Result 1.2), the ballot / reflection-principle formula (Result 1.3), and
  Proposition 1.5 (periodic points are fixed, orbits are convex, and each orbit has a unique fixed
  point).
- **Rank, Products, and Orbits on `𝒪_n` (Section 2).** Mean, variance, and standard deviation of
  the rank of a random member of `𝒪_n` (Lemma 2.1), the limiting miss probability `E(Z_k) → 1/(1+k)`
  for products of `k` random elements of `𝒪_n` (Theorem 2.5), the mean orbit count
  `E(Z_n) = 4^{n-1}/C(2n-1, n-1)` and Wallis/Stirling asymptotic `E(Z_n) ~ √(πn)/2` (Theorem 2.11),
  and the indecomposability probability `2/(n+1)` (Theorem 2.12).
- **Decreasing Maps `𝒞_n` and Modes on `𝒪_n` (Section 3).** `|𝒞_n| = C_n` (Theorem 3.1),
  indecomposable proportion `(n+1)/(2(2n-1))` (strictly decreasing to `1/4`, Proposition 3.2), mean
  orbit count `3n/(n+2)` (Proposition 3.3), orbit counts and recurrence `NC(n, k)` (Lemma 3.4),
  orbit distribution `(3.9)` with limiting distribution `k/2^{k+1}`, moments, mean `3`, variance `4`
  (corrected from `2`), and limiting modes `{1, 2}` (Theorem 3.8), comparison of `p_C(n, k)` with
  `k / 2^{k+1}` (Lemma 3.11), orbit distribution `(3.13)` on `𝒪_n` with recurrence (Lemma 3.15),
  repaired mode / bimodal theorem, minimum at `k = n`, and asymptotic `p(n, k) ~ 2k/n` (Theorem
  3.12), and the idempotent count `|E(𝒞_n)| = 2^{n-1}` and ratio asymptotic
  `R_n ~ √(πn)(n+1)/2^{n+1}` (Theorem 3.19).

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
  AI-generated mathematical formalization adapted from the source preprint. They include
  statement repairs, documented below under Formalization Notes. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Main Results

| Source Result | Lean Declaration |
| :--- | :--- |
| `𝒪_n`, `𝒞_n` | `Papers.arxiv_2611_15369.orderPres`, `Papers.arxiv_2611_15369.decOrderPres` |
| Orbits and their number | `Papers.arxiv_2611_15369.OrbitRel`, `Papers.arxiv_2611_15369.numOrbits` |
| Result 1.1 (i), (ii) | `Papers.arxiv_2611_15369.result_1_1_i`, `Papers.arxiv_2611_15369.result_1_1_ii` |
| Result 1.2 | `Papers.arxiv_2611_15369.result_1_2` |
| Result 1.3 (ballot numbers) | `Papers.arxiv_2611_15369.result_1_3` |
| Proof of Result 1.4 (partition of `𝒞_n`) | `Papers.arxiv_2611_15369.card_decOrderPres_succ` |
| Proposition 1.5 (cycles, convexity, fixed pts) | `Papers.arxiv_2611_15369.prop_1_5_cycles`, `Papers.arxiv_2611_15369.prop_1_5_convex`, `Papers.arxiv_2611_15369.numOrbits_eq_card_fixedPoints` |
| Order-preserving maps `S_r → X_n` (Section 2) | `Papers.arxiv_2611_15369.card_monotone_fin` |
| Lemma 2.1 (rank mean, variance, std dev) | `Papers.arxiv_2611_15369.lemma_2_1_mean`, `Papers.arxiv_2611_15369.lemma_2_1_variance`, `Papers.arxiv_2611_15369.lemma_2_1_stdDev` |
| Theorem 2.5 (limiting miss prob `1/(1+k)`) | `Papers.arxiv_2611_15369.theorem_2_5` |
| Theorem 2.11 (mean orbits & asymptotic) | `Papers.arxiv_2611_15369.theorem_2_11_mean`, `Papers.arxiv_2611_15369.theorem_2_11_asymptotic` |
| Theorem 2.12 (indecomposability prob `2/(n+1)`) | `Papers.arxiv_2611_15369.theorem_2_12` |
| Theorem 3.1 | `Papers.arxiv_2611_15369.theorem_3_1` |
| Proposition 3.2 (proportion, monotonicity, lim) | `Papers.arxiv_2611_15369.prop_3_2`, `Papers.arxiv_2611_15369.prop_3_2_strictAnti`, `Papers.arxiv_2611_15369.prop_3_2_tendsto` |
| Proposition 3.3 | `Papers.arxiv_2611_15369.sum_numOrbits_decOrderPres`, `Papers.arxiv_2611_15369.prop_3_3` |
| Lemma 3.4 (`NC(n, k)` formula & recurrence) | `Papers.arxiv_2611_15369.lemma_3_4_formula`, `Papers.arxiv_2611_15369.lemma_3_4_recurrence` |
| Theorem 3.8 (distribution, limit, moments, mode) | `Papers.arxiv_2611_15369.theorem_3_8_formula`, `Papers.arxiv_2611_15369.theorem_3_8_tendsto`, `Papers.arxiv_2611_15369.theorem_3_8_moments`, `Papers.arxiv_2611_15369.theorem_3_8_mean_variance`, `Papers.arxiv_2611_15369.theorem_3_8_lim_mode` |
| Lemma 3.11 | `Papers.arxiv_2611_15369.lemma_3_11_lt`, `Papers.arxiv_2611_15369.lemma_3_11_ge` |
| Formula (3.13) on `𝒪_n`, (3.18), (3.19) | `Papers.arxiv_2611_15369.probOrderPresOrbits_eq_pO`, `Papers.arxiv_2611_15369.pO_succ`, `Papers.arxiv_2611_15369.pO_lt_pO_succ_iff`, `Papers.arxiv_2611_15369.pO_succ_le_pO_iff` |
| Theorem 3.12 (unique/bimodal, min, asymptotic) | `Papers.arxiv_2611_15369.theorem_3_12_mode_unique`, `Papers.arxiv_2611_15369.theorem_3_12_mode_bimodal`, `Papers.arxiv_2611_15369.theorem_3_12_min_at_n`, `Papers.arxiv_2611_15369.theorem_3_12_asymptotic`, `Papers.arxiv_2611_15369.theorem_3_12_mode_counterexample_orbits` |
| Lemma 3.15 (`NO(n, k)` recurrence) | `Papers.arxiv_2611_15369.lemma_3_15`, `Papers.arxiv_2611_15369.lemma_3_15_add` |
| Theorem 3.19 (`|E(𝒞_n)| = 2^{n-1}` & asymptotic) | `Papers.arxiv_2611_15369.card_idempotent_decOrderPres`, `Papers.arxiv_2611_15369.theorem_3_19` |

Non-vacuity witnesses are in `Papers/arxiv_2611_15369/NonVacuity.lean`.

## Formalization Notes

1. **The mode in Theorem 3.12 is off by one.** Theorem 3.12 states that the distribution
   (3.13) has a unique mode at `⌊(√(1+2n) - 1)/2⌋` unless `1 + 2n` is a perfect square. By
   (3.18), `p(n, k+1) > p(n, k)` iff `2k(k+1) < n` (3.19), i.e. iff `k < x` with
   `x = (√(1+2n) - 1)/2`. So `p(n, ·)` increases up to `⌊x⌋ + 1` when `x` is not an integer,
   and the unique mode is `⌊x⌋ + 1 = ⌊(√(1+2n) + 1)/2⌋`. For example, for `n = 5`:
   `1 + 2n = 11` is not a square and `⌊(√11 - 1)/2⌋ = 1`, but
   `p(5, 1) = 1/3 < p(5, 2) = 8/21` (`theorem_3_12_mode_counterexample_orbits`). For `n = 2, 3`
   the stated mode is `0`, which is not even a possible orbit number. The bimodal case (`1 + 2n`
   a perfect square, modes `x` and `x + 1`) is stated correctly. The repaired statements
   (`theorem_3_12_mode_unique` and `theorem_3_12_mode_bimodal`) prove the exact mode structure
   directly for `probOrderPresOrbits`.
2. **Limiting variance in Theorem 3.8 is `4`, not `2`.** For the limiting distribution
   `p_k = k / 2^{k+1}` (`k ≥ 1`), the mean is `E[X] = ∑ k² / 2^{k+1} = 3` and the second moment
   is `E[X²] = ∑ k³ / 2^{k+1} = 13`, so the limiting variance is `E[X²] - E[X]² = 13 - 9 = 4`
   (standard deviation `2`), whereas the paper states variance `2` (`theorem_3_8_mean_variance`).
3. **Base point.** Maps are on `Fin n = {0, …, n-1}` rather than `{1, …, n}`; "decreasing"
   reads `f i ≤ i` in both.
4. **Indecomposability.** "Indecomposable" (one component) is formalized as
   `numOrbits f = 1`, with orbits defined exactly as in the paper
   (`i α^r = j α^s` for some `r, s ≥ 1`); `numOrbits` is the number of classes of this
   equivalence relation.

All declarations are `sorry`-free and depend only on the standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
