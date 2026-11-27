# A counterexample to mask-conditional coverage for CP-MDA-Nested

A nominal 90% prediction interval from the original CP-MDA-Nested algorithm can cover only 85.03% of fully observed test cases, even when a fair coin determines whether a feature is missing. More generally, the conditional error can approach twice its nominal level.

Read the [two-page proof](nested-conformal-counterexample.pdf) or its [LaTeX source](nested-conformal-counterexample.tex). The question comes from [Zaffran et al., ICML 2023, immediately after Theorem 5.3](https://proceedings.mlr.press/v202/zaffran23a/zaffran23a.pdf). The example shows that the lower coverage bound in [their follow-up, Theorem 4.3](https://arxiv.org/pdf/2405.15641), is sharp.

## Verification

The [Lean 4 proofs and instructions](lean/README.md) cover a finite counterexample with seven possible feature values and 99 calibration rows. Its exact coverage is 89.6161% to four decimal places. A second theorem constructs examples approaching the worst-case bound at every rational nominal error strictly between zero and one half.

This is an AI-assisted research note. The finite counts and rational sharpness theorems were checked with Lean 4.19.0. The correspondence to the published algorithm and assumptions is explained in the note. Publication priority and independent peer review remain open.
