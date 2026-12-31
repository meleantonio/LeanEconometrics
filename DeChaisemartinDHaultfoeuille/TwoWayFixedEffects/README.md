# Two-way fixed effects with heterogeneous treatment effects, in Lean

This standalone project in
[LeanEconomics/LeanEconometrics](https://github.com/LeanEconomics/LeanEconometrics)
formalises the sharp binary treatment results of the following paper.
[Return to the library index](../../README.md).

de Chaisemartin, C. & D'Haultfœuille, X. (2020), “Two-Way Fixed Effects Estimators with
Heterogeneous Treatment Effects”, *American Economic Review* 110(9): 2964–2996,
DOI [10.1257/aer.20181169](https://doi.org/10.1257/aer.20181169).

Internal numbering and pages follow [arXiv:1803.08807v7](https://arxiv.org/abs/1803.08807v7)
(5 Mar 2020). Assumptions 1–5 appear on pp. 5–6, Theorem 1 and footnote 7 on p. 7, the
2×3 example on p. 8, Proposition 1 and Assumption 6 on p. 9, and Corollary 1 on pp. 10–11.
Appendix A, pp. 28–29, gives Lemma 1 and the proofs of Theorem 1 and Proposition 1.
The proof of Corollary 1(1) is on p. 30. These references have **not been verified
against the published AER print** (pp. 2964–2996).

## What the coefficient measures

Conditional on the treatment panel, Theorem 1 expresses the mean two-way fixed effects
(TWFE) coefficient as a weighted sum of conditional cell effects. The unconditional
result averages over treatment designs. In the equal-size version of the paper's 2×3
example, one of the three treated cells gets a negative coefficient. Lean checks the
following exact values using zero-based indices.

| Group, period | Residual ε | Normalized weight w | Effective weight W | Effect Δ | W × Δ |
| --- | ---: | ---: | ---: | ---: | ---: |
| 0, 2 | 1/6 | 3/2 | 1/2 | 1 | 1/2 |
| 1, 1 | 1/3 | 3 | 1 | 1 | 1 |
| 1, 2 | −1/6 | −3/2 | −1/2 | 4 | −2 |

The average treatment effect on the treated (ATT) is **2**, while the TWFE coefficient
is **−1/2**. The first difference in differences (DID) compares the early adopter with
a group still untreated. The second DID subtracts the increase in the early adopter's
effect from the late adopter's effect. Their average is the TWFE coefficient.
The deterministic example also satisfies the probability-space hypotheses of Theorem 1.
Both expectations in the theorem equal −1/2. With all three effects equal to one, the
coefficient and ATT both equal one.

The proofs work for arbitrary finite group and period types. They establish existence
and uniqueness of the weighted residual, identify the non-collinearity condition, and
prove that the effective weights of treated cells sum to one. Common growth gives the
closed form and the weight comparisons in Proposition 1. Corollary 1(1) gives the least
effect dispersion compatible with a fixed coefficient and zero conditional ATT. The
proof constructs effects attaining the bound.

The outcome model uses the conditional-mean implications of Assumptions 3–5.
`CDH.theorem_one_from_outcomes` starts from random cell outcomes and effects on a
probability space. It proves the conditional regression formula and integrates the
decomposition using Mathlib's conditional expectation. The [source map](docs/source-map.md)
lists the precise results and exclusions. The [corrections](docs/corrections.md) explain
the hypotheses, the equal-size calculation on p. 8 and the growth typo on p. 29.

## Library map

The library contains **91 theorems** in namespace `CDH`. Import `CDHTwoWayFixedEffects`
for the full library.

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Panel](CDHTwoWayFixedEffects/Panel.lean) | 10 | Sharp panels, sizes, means and treated shares |
| [Residuals](CDHTwoWayFixedEffects/Residuals.lean) | 28 | Weighted projection, orthogonality, weights, common growth and double demeaning |
| [Decomposition](CDHTwoWayFixedEffects/Decomposition.lean) | 25 | Lemma 1, both forms of Theorem 1, conditional bias and Corollary 1(1) |
| [Monotonicity](CDHTwoWayFixedEffects/Monotonicity.lean) | 10 | Proposition 1 and comparisons across dates and adoption cohorts |
| [Counterexample](CDHTwoWayFixedEffects/Counterexample.lean) | 18 | Six residuals, both weight conventions, two DIDs, sign reversal and equal effects |

## Build and verify

Run from this directory with Lean and Mathlib `v4.34.0`. The only direct dependency is Mathlib.

```sh
lake exe cache get $(grep -h '^import Mathlib\.' CDHTwoWayFixedEffects/*.lean | cut -d' ' -f2 | sort -u)
lake build
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier checks the module inventory and theorem counts, rebuilds the library,
then re-elaborates [all contributed source](verification/FreshAudit.lean) together.
Warnings fail the check. The [audit record](verification/verification.json) lists the
axioms of every named declaration, allowing only `propext`, `Classical.choice` and `Quot.sound`.
