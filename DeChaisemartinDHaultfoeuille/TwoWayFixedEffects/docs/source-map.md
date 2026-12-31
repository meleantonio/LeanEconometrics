# Source map for Two-Way Fixed Effects Estimators with Heterogeneous Treatment Effects

de Chaisemartin, C. & D'Haultfœuille, X. (2020), “Two-Way Fixed Effects Estimators with
Heterogeneous Treatment Effects”, *American Economic Review* 110(9): 2964–2996,
DOI [10.1257/aer.20181169](https://doi.org/10.1257/aer.20181169).

Internal numbering and pages follow [arXiv:1803.08807v7](https://arxiv.org/abs/1803.08807v7)
(5 Mar 2020). Assumptions 1–5 appear on pp. 5–6, Theorem 1 and footnote 7 on p. 7, the
2×3 example on p. 8, Proposition 1 and Assumption 6 on p. 9, and Corollary 1 on pp. 10–11.
Appendix A, pp. 28–29, gives Lemma 1 and the proofs of Theorem 1 and Proposition 1.
The proof of Corollary 1(1) is on p. 30. These references have **not been verified
against the published AER print** (pp. 2964–2996).

Names are relative to `CDH`. In the tables, `P` abbreviates `PanelDesign`, `R` abbreviates
`TWFEResidual` and `M` abbreviates `ConditionalOutcomes`. Thus `R.unique` denotes
`CDH.TWFEResidual.unique`. See the [corrections](corrections.md) for the exact model and
the two counterexamples to intermediate claims. The sole direct dependency is Mathlib.

## Design and residuals

| Source | Claim or definition | Lean |
| --- | --- | --- |
| §2, pp. 4–6, Assumptions 1–2 | Positive cell sizes, one binary treatment per cell | [Panel](../CDHTwoWayFixedEffects/Panel.lean), `PanelDesign`, `P.pos`, `P.binary`, `P.treatment_nonneg` |
| §2, pp. 4, 6 | Group, period and panel sizes and means | `P.groupTotal`, `P.periodTotal`, `P.total`, `P.groupMean`, `P.periodMean`, `P.grandMean`, `P.groupTotal_pos`, `P.periodTotal_pos`, `P.total_pos` |
| §3.1, p. 7, (2) | Treated total, shares and restriction of sums to treated cells | `P.treatedTotal`, `P.treatedTotal_nonneg`, `P.treatedTotal_pos`, `P.share`, `P.mass`, `P.mass_nonneg`, `P.mass_pos`, `P.sum_mass`, `P.sum_treated` |
| Regression 1, pp. 6–7, footnotes 5–6, (5)–(6), p. 29 | Weighted fit of treatment and both normal equations | [Residuals](../CDHTwoWayFixedEffects/Residuals.lean), `TWFEResidual`, `R.decomp`, `R.groupFOC`, `R.periodFOC` |
| Regression 1, pp. 6–7 | Existence for any positive sizes via finite-dimensional projection | `fixedEffects`, `P.weightedForm`, `P.weightedForm_nondegenerate`, `P.exists_weighted_projection`, `P.exists_residual` |
| (4)–(7), pp. 28–29 | Orthogonality, Frisch–Waugh identity and uniqueness of the residual | `R.orthogonal`, `R.frisch_waugh`, `R.orthogonal_difference`, `R.weighted_sq_pos`, `R.unique` |
| Footnote 4, p. 6 | Non-collinearity, positive cross product and existence of treatment | `R.Noncollinear`, `R.noncollinear_iff`, `R.cross_pos`, `R.exists_treated`, `R.treatedTotal_pos` |
| Weight definition, p. 7, (9), p. 29 | Mean treated residual, its sum-of-squares formula and positivity | `R.denom`, `R.denom_eq_treated`, `R.denom_eq_cross`, `R.denom_eq_sq`, `R.denom_pos` |
| Theorem 1, p. 7, footnote 12, p. 11 | Normalized residual, effective coefficient, recovery by division, sum to one | `R.w`, `R.W`, `R.W_div_share`, `R.sum_W`, `R.sum_mass_w`, `R.sum_treated_W` |

## Conditional and unconditional decomposition

All entries in this table are in [Decomposition](../CDHTwoWayFixedEffects/Decomposition.lean).

| Source | Claim or definition | Lean |
| --- | --- | --- |
| Assumptions 3–5, pp. 5–6, Lemma 1, p. 28 | Conditional treatment identity and common untreated changes, including the passage from adjacent dates to arbitrary pairs | `ConditionalOutcomes`, `M.observed`, `M.common`, `M.ofMeans`, `M.changes_of_adjacent`, `M.ofAdjacentMeans` |
| Lemma 1, p. 28 | Conditional DID for arbitrary groups and periods | `M.lemma_one` |
| (2), p. 7 and §3.2, p. 10 | Conditional ATT | `P.att`, `P.att_eq_treated` |
| Regression 1, p. 6, (4), p. 28 | Cell-level coefficient, loadings on outcomes, conditional estimand | `R.coefficient`, `R.loading`, `R.coefficient_eq_sum`, `R.beta` |
| (5)–(9), p. 29 | Cancellation of untreated outcomes and normalization of cell contributions | `R.untreated_zero`, `R.mass_mul_w` |
| Theorem 1, footnote 7, p. 7, (10), p. 29 | Conditional weighted sum and normalization, in indicator and treated-cell notation | `R.decomposition`, `R.theorem_one_conditional` |
| Theorem 1, pp. 7, 28–29 | Conditional expectation of finite weighted sums and iterated expectations | `condExp_sum_eq`, `condExp_panel`, `integral_eq_of_condExp_eq` |
| Theorem 1, p. 7 | Unconditional equality given the a.e. interpretation of (4), or deriving (4) from random outcomes | `theorem_one_unconditional`, `theorem_one_from_outcomes` |
| pp. 8, 10–11, 30 | Homogeneous effects, conditional covariance identity and unit weights | `R.homogeneous`, `R.bias`, `R.unit_weights` |
| §3.2, pp. 10–11 | Population-weighted standard deviations, characterization and consequence of zero weight dispersion | `P.sigmaDelta`, `R.sigmaW`, `R.sigmaW_sq`, `R.sigmaW_eq_zero_iff`, `R.beta_eq_att_of_sigmaW_zero` |
| Corollary 1(1), pp. 10–11, 30 | Cauchy–Schwarz for bias and both forms of the bound at zero ATT | `R.abs_bias_le`, `R.abs_beta_le`, `R.sigmaDelta_lower_bound` |
| Corollary 1(1), pp. 11, 30 | Construct admissible effects, preserve the target coefficient, attain the minimum and prove it is least | `M.ofEffects`, `M.withEffects`, `R.sharpEffects`, `R.sharpEffects_att`, `R.sharp_attainment`, `R.corollary_one` |

## Common growth and staggered adoption

| Source | Claim or definition | Lean |
| --- | --- | --- |
| Proposition 1, pp. 9, 29 | Adjacent growth across groups iff positive separable sizes on `Fin n` | [Residuals](../CDHTwoWayFixedEffects/Residuals.lean), `P.CommonGrowth`, `P.Separable`, `P.commonGrowth_iff_separable` |
| pp. 8, 29 | Factorization by margins, repeated weighted averaging and double demeaning | `P.size_mul_total`, `P.sum_periodMean`, `P.sum_groupMean`, `P.doubleDemeaned` |
| (5)–(6), p. 29 | Both normal equations and uniqueness of the closed form | `P.doubleDemeaned_groupFOC`, `P.doubleDemeaned_periodFOC`, `P.separableResidual`, `R.eps_eq_doubleDemeaned` |
| Appendix A, p. 29 | Time-invariant growth within each group can violate the normal equations | `GrowthTypo.design`, `GrowthTypo.time_invariance_insufficient` |
| Proposition 1, p. 9 | Both strict comparisons for any finite panel under separability, and for common growth on `Fin n` | [Monotonicity](../CDHTwoWayFixedEffects/Monotonicity.lean), `R.w_lt_iff_periodMean_gt`, `R.w_lt_iff_groupMean_gt`, `R.proposition_one` |
| Assumption 6, pp. 9–10 | Staggered treatment, persistence and first adoption | `P.Staggered`, `P.staggered_monotone`, `P.treated_later`, `P.AdoptsAt`, `P.adoptsAt_of_first` |
| Discussion, p. 10 | Period shares, earlier adoption and weak and strict weight comparisons | `P.periodMean_monotone`, `P.groupMean_adoption`, `R.staggered_weights`, `R.earlier_adopter_weights` |

## Worked example

All names here are relative to `CDH.Example` in
[Counterexample](../CDHTwoWayFixedEffects/Counterexample.lean). Group and period indices
start at zero.

| Source | Claim or definition | Lean |
| --- | --- | --- |
| p. 8, Assumption 6 on p. 9 | Equal-size 2×3 panel, adoption paths and residual fit | `panel`, `staggered`, `separable`, `fit`, `residuals`, `noncollinear` |
| p. 8 | Treated total, denominator, both sets of weights and both negative signs | `treated_total`, `denominator`, `weights`, `effective_weights`, `negative_weights` |
| pp. 8–9 | Arbitrary effects and the two DID comparisons using conditional outcomes | `decomposition`, `did₁`, `did₂`, `did₁_eq`, `did₂_eq`, `did_decomposition` |
| p. 8 | All treated effects positive, ATT 2 and coefficient −1/2, then constant unit effects | `reversal`, `positive_effects`, `sign_reversal`, `sign_reversal_unconditional`, `homogeneous` |
| p. 8 | Common growth alone does not fix the residuals to the displayed numbers | `unequal`, `unequal_residual` |

## Scope boundaries

* The analysis begins with group-period cells. Individual aggregation in §2 and the
  individual regression equivalence in footnote 5 motivate this representation. The library
  uses Regression 1 in its cell-level Frisch–Waugh form.
* Corollary 1(2) requires a separate optimization over ordered weights with sign restrictions.
  Only part 1 is covered. Assumption 7 and Corollary 2 concern a restriction in expectation
  on the covariance. The library proves the conditional covariance identity.
* Regression 2, Theorem 2, Proposition 2 and Assumption 8 concern first differences.
  Assumptions 9–13 and Theorems 3–4 address the switcher estimator and placebo test.
  These are distinct estimators outside the TWFE decomposition.
* The empirical applications and the Web Appendix (Assumptions S1–S10, Proposition S1,
  Lemmas S1–S4 and Theorems S1–S6) involve data, additional designs, covariates or
  asymptotic inference beyond this finite sharp-treatment result.
