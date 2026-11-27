# Math research notes

Research notes on statistics, uncertainty quantification, and related mathematics. Each note links the question to its source and states which parts of the argument were checked in Lean.

## 1. Coverage of conformal intervals with missing data

A nominal 90% prediction interval from the original CP-MDA-Nested algorithm can cover only 85.03% of fully observed test cases, even when a fair coin determines whether a feature is missing. More generally, the conditional error can approach twice its nominal level.

Read the [two-page proof](nested-conformal-counterexample.pdf) or its [LaTeX source](nested-conformal-counterexample.tex). The question comes from [Zaffran et al., ICML 2023, immediately after Theorem 5.3](https://proceedings.mlr.press/v202/zaffran23a/zaffran23a.pdf). The example shows that the lower coverage bound in [their follow-up, Theorem 4.3](https://arxiv.org/pdf/2405.15641), is sharp.

The [Lean 4 proofs and instructions](lean/README.md) cover a finite counterexample with seven possible feature values and 99 calibration rows. Its exact coverage is 89.6161% to four decimal places. A second theorem constructs examples approaching the worst-case bound at every rational nominal error strictly between zero and one half.

## 2. Power of Šidák and Hochberg multiple tests

Can one rule match both methods' power on every alternative while keeping the chance of any false rejection at 5%? Two tests suffice to rule this out. For three specific alternatives with a known uniform null, the exact large-sample tradeoff is a loss of 1.146 percentage points of power in the worst of the three cases.

Read the [three-page proof](multiple-testing-power/no-uniform-domination.pdf), its [LaTeX source](multiple-testing-power/no-uniform-domination.tex), or the [conjecture in Biscio, Mazoyer, and Vejling, Section 3](https://arxiv.org/html/2501.18195v3#S3). With Lean 4.19.0, run `lean multiple-testing-power/FiniteCertificate.lean` from the repository root. The [certificate](multiple-testing-power/FiniteCertificate.lean) checks the finite event inequality, rank cutoff, and arithmetic. The note gives the probability argument and the sharp large-sample result.

## 3. The sharp constant in a binomial–beta inequality

Margaret Kail asked whether a binomial excess and a beta integral obey an inequality with universal constant 3. The [direct proof](binomial-beta-inequality/binomial-beta-inequality.pdf) gives the optimal constant, 2 exp(γ/2) ≈ 2.66914, where γ is Euler's constant. It proves the bound for all parameters and exhibits a sequence approaching it. [Original question](https://mathoverflow.net/questions/403324/is-this-conjecture-about-the-binomial-and-beta-distributions-true) · [LaTeX source](binomial-beta-inequality/binomial-beta-inequality.tex)

With Lean 4.19.0, run `lean binomial-beta-inequality/BinomialIdentity.lean` from the repository root. The [certificate](binomial-beta-inequality/BinomialIdentity.lean) checks the polynomial identities connecting the binomial mean excess to the beta distribution. The PDF proves the analytic inequalities and the limiting constant.

These are AI-assisted research notes. Publication priority and independent peer review remain open.
