# Formalization of `arxiv:2611.22290`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title:** A Little Advice Suffices: Diffie-Hellman Is as Hard as Discrete Logarithm
- **Author:** Yuwen Zhou
- **Source:** <https://arxiv.org/abs/2611.22290v1>
- **License:** Original paper copyright (c) 2026 the author(s), licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), provided without warranties. This Lean 4 formalization is an adapted work licensed under `Apache-2.0`; mathematical statements and proofs are translated and formalized in Lean 4, and no endorsement by the original author is implied.

## Scope

This is a **partial formalization** covering the algebraic reduction and its conditional or simplified consequences:

- **Formalized in full:** Black-box field arithmetic from a Diffie–Hellman oracle (`lem:dh-bbf`), Tonelli–Shanks square roots and Cantor arithmetic over black-box fields (`MumfordBBF.lean`, `PolyBBF.lean`, `CantorBBF.lean`), Hidden Pohlig–Hellman algorithm in abelian $q$-groups (`lem:ph`), Sylow CRT and black-box Maurer genus-2 Jacobian reduction (`thm:main` / Theorem 1 via `maurerExtractBBF` / `maurerExtractDH`, and `cor:bbf` via `cor_bbf`), `prime_sq_dvd_le_sqrt`, and `maurerVerify` / `maurerAmplifyLoop`.
- **Conditional or simplified:** `prop_goodcurve` / `prop_goodcurve_of_smooth` (`prop:goodcurve`) depend on the three external hypotheses listed under `## Conditional Hypotheses` below; `lem_density_of_smooth` proves pigeonhole extraction from a density hypothesis; `cor_imperfect` proves deterministic soundness/completeness of `maurerAmplifyLoop` together with real-arithmetic bounds `(1 - q)^k ≤ (1/3)^k` and `1/q ≤ 3/2` (without a probability space); and `thm_char_crt` proves CRT combination given a prime-power modular oracle `modOracle`.

## Conditional Hypotheses

The results `prop_goodcurve` and `prop_goodcurve_of_smooth` in [`Consequences.lean`](Papers/arxiv_2611_22290/Consequences.lean) are conditional on the following explicit parameters:

1. **`ZetaZeroFree (1 / 8)` (`thm:qrh`):** Zero-free strip $\operatorname{Re} s > 7/8$ ($s \neq 1$) for the Riemann zeta function from the unrefereed 2026 preprint `[OAI26]`, passed as an explicit `Prop` hypothesis rather than an axiom.
2. **`SmoothIntervalInput` (`thm:smooth` + `[HT86]`):** Parameterizes the short-interval smooth-number count lower bound `p < ((lppInterval p).filter (IsYSmooth (yBound p K))).card` for `K ≥ 25 > 268/11`.
3. **`LPPInput` (`thm:lpp`, `[LPP02, Thm. 1.1]`):** Parameterizes Lenstra–Pila–Pomerance's bound that at most `p` integers in `lppInterval p` fail to arise as `σ.totalOrder` for some `Genus2CurveData p`.

## Main Results

| Source Result | Lean Declaration | Module | Notes |
| :--- | :--- | :--- | :--- |
| Lemma 2 (`lem:dh-bbf`) | `Papers.arxiv_2611_22290.lem_dh_bbf` | [`BlackBoxField.lean`](Papers/arxiv_2611_22290/BlackBoxField.lean) | Unconditional |
| Hidden Pohlig–Hellman (`lem:ph`) | `Papers.arxiv_2611_22290.lem_ph` | [`HiddenPohligHellman.lean`](Papers/arxiv_2611_22290/HiddenPohligHellman.lean) | Unconditional |
| Theorem 1 (`thm:main`) | `Papers.arxiv_2611_22290.thm_main` | [`MaurerReduction.lean`](Papers/arxiv_2611_22290/MaurerReduction.lean) | Parameterized over `Genus2CurveData p` |
| Proposition (`prop:goodcurve`) | `Papers.arxiv_2611_22290.prop_goodcurve` | [`Consequences.lean`](Papers/arxiv_2611_22290/Consequences.lean) | Conditional on `ZetaZeroFree (1/8)`, `SmoothIntervalInput`, `LPPInput` |
| Proposition (`prop:goodcurve` + `thm:main`) | `Papers.arxiv_2611_22290.prop_goodcurve_of_smooth` | [`Consequences.lean`](Papers/arxiv_2611_22290/Consequences.lean) | Conditional on `ZetaZeroFree (1/8)`, `SmoothIntervalInput`, `LPPInput` |
| Lemma (`lem:density`) | `Papers.arxiv_2611_22290.lem_density_of_smooth` | [`Consequences.lean`](Papers/arxiv_2611_22290/Consequences.lean) | Pigeonhole extraction from density hypothesis |
| Corollary (`cor:imperfect`) | `Papers.arxiv_2611_22290.cor_imperfect` | [`Consequences.lean`](Papers/arxiv_2611_22290/Consequences.lean) | Deterministic loop + real-arithmetic bounds |
| Theorem (`thm:char`) | `Papers.arxiv_2611_22290.thm_char_crt` | [`Consequences.lean`](Papers/arxiv_2611_22290/Consequences.lean) | CRT combination from `modOracle` |
| Corollary (`cor:bbf`) | `Papers.arxiv_2611_22290.cor_bbf` | [`Consequences.lean`](Papers/arxiv_2611_22290/Consequences.lean) | Unconditional (`thm_main_bbf` + `thm_main`) |
| Joint non-vacuity witnesses | `Papers.arxiv_2611_22290.witnessCurve3` | [`NonVacuity.lean`](Papers/arxiv_2611_22290/NonVacuity.lean) | Witnesses `lem_dh_bbf`, `lem_ph`, `thm_main` at `p = 3` |

## Formalization Notes

- **Genus-2 Jacobian interface:** `Genus2CurveData p` packages a squarefree monic quintic $f \in \mathbb{F}_p[X]$, its 4-generator Jacobian basis $(B_1, \dots, B_4)$ with order chain $n_1 \mid n_2 \mid n_3 \mid n_4$, quadratic non-residue $\xi$, an explicit group isomorphism `toMumford : J ≃ ReducedMumford (ZMod p) f` intertwining `0`, `+`, `-` with Cantor's algorithm, and Weil-bound shift density $\ge p/3$ for $p \ge 150$. `witnessCurve3` instantiates this with the smooth genus-2 curve $y^2 = X^5 + 2X^4 + 2X^2 + 2$ over $\mathbb{F}_3$ ($J \simeq \mathbb{Z}/7\mathbb{Z}$; note that `witnessCurve3.weil_density` holds vacuously because $p = 3 < 150$).
- **Unrefereed preprint input:** In accordance with project guidelines, `[OAI26]` (`thm:qrh`) is treated as an explicit hypothesis rather than an axiom.
