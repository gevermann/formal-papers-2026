# Formalization of *Non-Trivial Zero-Knowledge Implies One-Way Functions*

> This formalization is of `arXiv:2602.17651v1` — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title:** Non-Trivial Zero-Knowledge Implies One-Way Functions
- **Authors:** Suvradip Chakraborty, James Hulett, Dakshita Khurana, Kabir Tomer
- **Source:** <https://arxiv.org/abs/2602.17651v1>
- **License:** Original paper copyright (c) 2026 the authors, licensed under `CC-BY-4.0` (<https://creativecommons.org/licenses/by/4.0/>), provided without warranties. This Lean 4 formalization is an adapted work licensed under `Apache-2.0`; no endorsement by the original authors is implied.

## Scope

This package formalizes the main reductions, hybrid accounting, and amplification corollaries of Chakraborty, Hulett, Khurana, and Tomer (`arXiv:2602.17651v1`):

- `Papers.arxiv_2602_17651.Prelims`: Asymptotic predicates (`PolyBounded`, `Negligible`, `Noticeable`, `NoticeablyLt`), finite distributions (`FinDist`) and statistical distance (`statDist`, `abs_expectation_sub_le_statDist`), exponential tail helper (`one_sub_inv_pow_le_exp_neg`), and the abstract complexity world (`CryptoWorld`) encoding `ioP/poly`, `ioBPP/poly`, `OWF`, `aiOWF`, and the `[LMP]` decision-to-inversion interface.
- `Papers.arxiv_2602_17651.NIZKToOWF`: Section 3 — Claim 1 (`clm_bad_crs`), decider gap (`nizk_decider_gap`), Theorem 7 (`thm_nizk_to_owf_wc`), and Corollary 3 (`cor_nizk_to_owf`).
- `Papers.arxiv_2602_17651.ZKToOWF`: Section 4 — Lemma 5 (`lem_zk_p_tilde_good`), Lemma 6 (`lem_zk_dist_sim_prob`), Lemma 7 (`lem_zk_dist_catch_good`), Claim 3 (`clm_zk_hyb_1`), Claim 4 (`clm_zk_hyb_2`), Claim 2 (`clm_zk_hyb_main`), inductive telescoping (`zk_inductive_telescoping`), Theorem 8 (`thm_zk_to_owf_wc`), and Corollary 4 (`cor_zk_to_owf`).
- `Papers.arxiv_2602_17651.AmplificationAndPrivateCoin`: Section 5 (`cor_nizk_amp_stat`, `cor_zk_amp_stat`) and Appendix A (`dist_inv_swap_bound`, `private_to_public_error_step`, `thm_private_to_public`, `cor_private_to_public`).
- `Papers.arxiv_2602_17651.NonVacuity`: Concrete unconditional witnesses (`sampleBadCRSAccount`, `sampleZKHybridAccount`, `bernoulliHalf`).

## Main Results

| Source Result | Lean Declaration |
| :--- | :--- |
| Statistical distance expectation bound | `Papers.arxiv_2602_17651.abs_expectation_sub_le_statDist` |
| Claim 1 (`clm:bad-crs`) | `Papers.arxiv_2602_17651.clm_bad_crs` |
| Theorem 7 (`thm:nizk-to-owf-wc`) | `Papers.arxiv_2602_17651.thm_nizk_to_owf_wc` |
| Corollary 3 (`cor:nizk-to-owf`) | `Papers.arxiv_2602_17651.cor_nizk_to_owf` |
| Lemma 6 (`lem:zk-dist-sim-prob`) | `Papers.arxiv_2602_17651.lem_zk_dist_sim_prob` |
| Claim 3 (`clm:zk-hyb-1`) | `Papers.arxiv_2602_17651.clm_zk_hyb_1` |
| Claim 4 (`clm:zk-hyb-2`) | `Papers.arxiv_2602_17651.clm_zk_hyb_2` |
| Claim 2 (`clm:zk-hyb-main`) | `Papers.arxiv_2602_17651.clm_zk_hyb_main` |
| Equation (1) telescoping | `Papers.arxiv_2602_17651.zk_inductive_telescoping` |
| Theorem 8 (`thm:zk-to-owf-wc`) | `Papers.arxiv_2602_17651.thm_zk_to_owf_wc` |
| Corollary 4 (`cor:zk-to-owf`) | `Papers.arxiv_2602_17651.cor_zk_to_owf` |
| Corollary 5 (`cor:nizk-amp-stat`) | `Papers.arxiv_2602_17651.cor_nizk_amp_stat` |
| Corollary 6 (`cor:zk-amp-stat`) | `Papers.arxiv_2602_17651.cor_zk_amp_stat` |
| Theorem 11 (`thm:private-to-public`) | `Papers.arxiv_2602_17651.thm_private_to_public` |
| Corollary 7 (`cor:private-to-public`) | `Papers.arxiv_2602_17651.cor_private_to_public` |

## Formalization Notes

- External complexity-theoretic and cryptographic theorems (`[LMP]` average-case hardness & decision-to-inversion reduction, `[AK25]` NIZK amplification, `[BJY97]` OWF-to-ZK) are taken as explicit structure/theorem hypotheses rather than axioms, keeping the entire development within standard Lean axioms.
