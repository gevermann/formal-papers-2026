# Formalization of *Non-Trivial Zero-Knowledge Implies One-Way Functions*

> This formalization is of `arXiv:2602.17651v1` — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title:** Non-Trivial Zero-Knowledge Implies One-Way Functions
- **Authors:** Suvradip Chakraborty, James Hulett, Dakshita Khurana, Kabir Tomer
- **Source:** <https://arxiv.org/abs/2602.17651v1>
- **License:** Original paper copyright (c) 2026 the authors, licensed under `CC-BY-4.0` (<https://creativecommons.org/licenses/by/4.0/>), provided without warranties. This Lean 4 formalization is an adapted work licensed under `Apache-2.0`; no endorsement by the original authors is implied.

## Scope

This package formalizes the main reductions, hybrid accounting, and amplification corollaries of Chakraborty, Hulett, Khurana, and Tomer (`arXiv:2602.17651v1`):

- `Papers.arxiv_2602_17651.Prelims`: Asymptotic predicates (`PolyBounded`, `Negligible`, `Noticeable`, `NoticeablyLt`), finite distributions (`FinDist`) and statistical distance (`statDist`, `abs_expectation_sub_le_statDist`), multiplicative/additive Chernoff bounds (`chernoff_mult_above_half`, `chernoff_mult_below_quarter`, `chernoff_add`, `one_sub_inv_pow_le_exp_neg`), and the computational model (`CompModel`, `Sampler`, `IoUE`, `IsAiOWF`, `IsOWF`, `HasDTIReduction`, `CryptoBridges`).
- `Papers.arxiv_2602_17651.NIZKToOWF`: Section 3 — `NIZKProtocol`, Claim 1 (`clm_bad_crs`), decider gap (`nizk_decider_gap`), Theorem 7 (`thm_nizk_to_owf_wc`), and Corollary 3 (`cor_nizk_to_owf`).
- `Papers.arxiv_2602_17651.ZKToOWF`: Section 4 (setup & estimator) — `PublicCoinZKProtocol`, `zkSampler`, `zkProverTilde`, `zkDecider`, estimator Chernoff bound (`lem_zk_est_error`), Lemma 6 (`lem_zk_dist_sim_prob`), and Lemma 7 (`lem_zk_dist_catch_good`).
- `Papers.arxiv_2602_17651.ZKToOWFReduction`: Section 4 (hybrids & reduction) — Claim 3 (`clm_zk_hyb_1`), Claim 4 (`clm_zk_hyb_2`), Claim 2 (`clm_zk_hyb_main`), inductive telescoping (`zk_inductive_telescoping`), Lemma 5 (`lem_zk_p_tilde_good`), Theorem 8 (`thm_zk_to_owf_wc`), and Corollary 4 (`cor_zk_to_owf`).
- `Papers.arxiv_2602_17651.AmplificationAndPrivateCoin`: Sections 3.1, 4.1, and 5 (`cor_nizk_amp_stat`, `cor_zk_amp_stat`, `PrivateCoinZKProtocol`, `privHybrid1`, `privHybrid2`, `privHybrid3`, `thm_private_to_public`, `cor_private_to_public`).
- `Papers.arxiv_2602_17651.NonVacuity`: Unconditional witnesses (`trivialCompModel`, `trivialNIZK`, `trivialPublicCoinZK`, `trivialPrivateCoinZK`).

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

- External complexity-theoretic bridges (`[ImpLev]` Theorem 6 and `[LMP]` Lemmas 1–2) are packaged in `CryptoBridges`, and `HasDTIReduction` is taken as an explicit hypothesis where needed, keeping the entire development within standard Lean axioms.
- In `thm_zk_to_owf_wc`, the proved zero-knowledge error factor is `(4 * r(n) + 1) * ε_zk(n)` (sharp under binary-padded round sampling `2 ^ Nat.clog 2 (r(n)) < 2 * r(n)` across the two hybrid distinguishers `zkHybDistMid` and `zkHybDistNext`, plus `1 * ε_zk(n)` for `P.ver`), rather than `(2 * r(n) + 1) * ε_zk(n)`. This leaves `cor_zk_to_owf` (where `ε_zk` is negligible) unchanged.
