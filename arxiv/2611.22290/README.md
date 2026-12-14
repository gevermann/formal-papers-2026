# Formalization of `arxiv:2611.22290`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title:** A Little Advice Suffices: Diffie-Hellman Is as Hard as Discrete Logarithm
- **Author:** Yuwen Zhou
- **Source:** <https://arxiv.org/abs/2611.22290v1>
- **License:** Original paper copyright (c) 2026 the author(s), licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), provided without warranties. This Lean 4 formalization is an adapted work licensed under `Apache-2.0`; mathematical statements and proofs are translated and formalized in Lean 4, and no endorsement by the original author is implied.

## Scope

This is a **partial formalization** covering the algebraic reduction and its conditional consequences:

- **Formalized in full:** Black-box field arithmetic from a Diffie–Hellman oracle (`lem:dh-bbf`), Tonelli–Shanks square roots and Cantor arithmetic over black-box fields (`MumfordBBF.lean`, `PolyBBF.lean`, `CantorBBF.lean`), Hidden Pohlig–Hellman algorithm in abelian $q$-groups (`lem:ph`), Sylow CRT and black-box Maurer genus-2 Jacobian reduction (`thm:main` / Theorem 1 via `maurerExtractBBF` / `maurerExtractDH`), `prop:goodcurve` (`prop_goodcurve` / `prop_goodcurve_of_smooth`, connecting `[p² - p^{3/2}/2, p² + p^{3/2}/2]` (`lppInterval`), `yBound p K ≤ (2 bitLen p)^K`, and $K > 268/11$ against `thm:lpp`), density extraction (`lem:density`), imperfect-oracle verified amplification and expected-time bound (`cor:imperfect`), composite-order CRT reduction (`thm:char`), black-box field corollary (`cor:bbf`), and smooth genus-2 non-vacuity witness (`NonVacuity.lean`).
- **Parameterized as explicit hypotheses:** The unrefereed 2026 preprint `thm:qrh` (`ZetaZeroFree (1 / 8)`, zero-free strip $\operatorname{Re} s > 7/8$) and external analytic/algebraic-geometry inputs (`thm:smooth` via `SmoothIntervalInput`, `thm:lpp` via `LPPInput`) are represented as explicit hypothesis parameters rather than axioms.

## Main Results

| Source Result | Lean Declaration | Module |
| :--- | :--- | :--- |
| Lemma 2 (`lem:dh-bbf`) | `Papers.arxiv_2611_22290.lem_dh_bbf` | [`BlackBoxField.lean`](Papers/arxiv_2611_22290/BlackBoxField.lean) |
| Hidden Pohlig–Hellman (`lem:ph`) | `Papers.arxiv_2611_22290.lem_ph` | [`HiddenPohligHellman.lean`](Papers/arxiv_2611_22290/HiddenPohligHellman.lean) |
| Theorem 1 (`thm:main`) | `Papers.arxiv_2611_22290.thm_main` | [`MaurerReduction.lean`](Papers/arxiv_2611_22290/MaurerReduction.lean) |
| Proposition (`prop:goodcurve`) | `Papers.arxiv_2611_22290.prop_goodcurve` | [`Consequences.lean`](Papers/arxiv_2611_22290/Consequences.lean) |
| Proposition (`prop:goodcurve` + `thm:main`) | `Papers.arxiv_2611_22290.prop_goodcurve_of_smooth` | [`Consequences.lean`](Papers/arxiv_2611_22290/Consequences.lean) |
| Lemma (`lem:density`) | `Papers.arxiv_2611_22290.lem_density_of_smooth` | [`Consequences.lean`](Papers/arxiv_2611_22290/Consequences.lean) |
| Corollary (`cor:imperfect`) | `Papers.arxiv_2611_22290.cor_imperfect` | [`Consequences.lean`](Papers/arxiv_2611_22290/Consequences.lean) |
| Theorem (`thm:char`) | `Papers.arxiv_2611_22290.thm_char_crt` | [`Consequences.lean`](Papers/arxiv_2611_22290/Consequences.lean) |
| Corollary (`cor:bbf`) | `Papers.arxiv_2611_22290.cor_bbf` | [`Consequences.lean`](Papers/arxiv_2611_22290/Consequences.lean) |
| Joint non-vacuity witnesses | `Papers.arxiv_2611_22290.witnessCurve3` | [`NonVacuity.lean`](Papers/arxiv_2611_22290/NonVacuity.lean) |

## Formalization Notes

- **Genus-2 Jacobian interface:** `Genus2CurveData p` packages a squarefree monic quintic $f \in \mathbb{F}_p[X]$, its 4-generator Jacobian basis $(B_1, \dots, B_4)$ with order chain $n_1 \mid n_2 \mid n_3 \mid n_4$, quadratic non-residue $\xi$, an explicit group isomorphism `toMumford : J ≃ ReducedMumford (ZMod p) f` intertwining `0`, `+`, `-` with Cantor's algorithm, and Weil-bound shift density $\ge p/3$ for $p \ge 150$. `witnessCurve3` instantiates this with the smooth genus-2 curve $y^2 = X^5 + 2X^4 + 2X^2 + 2$ over $\mathbb{F}_3$ ($J \simeq \mathbb{Z}/7\mathbb{Z}$).
- **Unrefereed preprint input:** In accordance with project guidelines, `[OAI26]` (`thm:qrh`) is treated as an explicit hypothesis rather than an axiom.
