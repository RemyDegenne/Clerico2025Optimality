# Comparator setup

Machine-checkable verification, with comparator (Lean's `lake comparator`, formerly
[leanprover/comparator](https://github.com/leanprover/comparator)),
that this repository proves the headline results claimed in [`formalization.yaml`](../formalization.yaml)
without having to read or trust the Lean development in `Clerico2025Optimality/`.

**Status.** Phase 1 (2026-12-11): every challenge is generated and compiles. Phase 2 (2026-12-12):
the project proves every headline result, with no `sorry`; `scripts/comparator-verify.sh` has not been
run yet.

Each challenge is one file that imports modules of LMLExplore, LML, Tau Ceti and Mathlib only (those
the project uses), no project modules and no sibling helpers.

## The trust story

For each headline theorem `Clerico2025Optimality.<name>` there is a challenge file `Challenge_<name>.lean` and a
config `<name>.json`; the list is `targets.txt`:

| paper result | challenge(s) |
|---|---|
| Proposition 1 (testing by betting with i.i.d. data, Ville) | `proposition_1` |
| Proposition 2 (coin betting strictly majorises the Hoeffding class) | `proposition_2` |
| Lemma 1 (a majorising class contains every maximal e-variable) | `lemma_1` |
| Lemma 2 (existence and uniqueness of the optimal e-class) | `lemma_2` |
| Lemma 3 (the majorant F_μ) | `lemma_3` |
| Theorem 1 (the coin-betting e-class is optimal) | `theorem_1` |
| Proposition 3 (confidence sequences) | `proposition_3` |
| Theorem 2 (the T-round coin-betting class is optimal) | `theorem_2` |
| Theorem 3 (the coin-betting e-processes are the optimal e-process class) | `theorem_3` |
| §6.2 (coin betting is maximal for the i.i.d. null) | `remark_iid_maximal` |
| §6.2 (coin betting is not optimal for the i.i.d. null, T ≥ 2; erratum E2) | `remark_iid_not_optimal` |
| Appendix A.2 (e-variables for two i.i.d. observations on three points) | `appendix_b_isEVar_iff` |
| §6.2 (an i.i.d. e-variable that is not a conditional one; corrected, erratum E4) | `appendix_b_example` |

The docstrings of the challenges, frozen with them, cite §6.1–§6.3 of the paper as §5.1–§5.3 and
Appendix A.2 as Appendix B; the table has the numbers of arXiv:2412.02640v4.

Each challenge states the theorem with `sorry`, with every definition of the project that the
statement rests on copied verbatim from its source by
[challenge-gen](https://github.com/LeanTrustBuilders/challenge-gen); the definitions of
LMLExplore, LML, Tau Ceti and Mathlib that it uses are imported. A reader checks the *statement*
(the challenge file) by hand and lets comparator check that the project proves exactly it, with
no axioms beyond `propext`, `Classical.choice` and `Quot.sound`, the proofs replayed through the
kernel. The config also lists the lemmas the definitions use, left `sorry` in the challenge and
proved by the project, and the theorems Lean makes of the proofs inside definitions.

## Regenerating and running

`scripts/make-challenges.py` regenerates every challenge and config from `targets.txt`;
`lake build Comparator` checks that they compile; `scripts/comparator-verify.sh [--insecure]`
runs comparator on every config (see the script header for the sandbox requirements).
