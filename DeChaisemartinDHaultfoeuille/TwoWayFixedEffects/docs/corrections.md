# Corrections and departures for Two-Way Fixed Effects Estimators with Heterogeneous Treatment Effects

de Chaisemartin, C. & D'Haultfœuille, X. (2020), “Two-Way Fixed Effects Estimators with
Heterogeneous Treatment Effects”, *American Economic Review* 110(9): 2964–2996,
DOI [10.1257/aer.20181169](https://doi.org/10.1257/aer.20181169).

Internal numbering and pages follow [arXiv:1803.08807v7](https://arxiv.org/abs/1803.08807v7)
(5 Mar 2020). Assumptions 1–5 appear on pp. 5–6, Theorem 1 and footnote 7 on p. 7, the
2×3 example on p. 8, Proposition 1 and Assumption 6 on p. 9, and Corollary 1 on pp. 10–11.
Appendix A, pp. 28–29, gives Lemma 1 and the proofs of Theorem 1 and Proposition 1.
The proof of Corollary 1(1) is on p. 30. These references have **not been verified
against the published AER print** (pp. 2964–2996).

Lean names below are relative to `CDH`. The [source map](source-map.md) gives the
complete inventory.

## Growth and the numerical example

1. **Appendix A, proof of Proposition 1, p. 29.** The proof says the growth ratio
   “does not depend on t”. The statement on p. 9 says it “does not vary across g”.
   The latter is the condition used in `PanelDesign.CommonGrowth`. At each date, all
   groups share a growth factor, which may change from date to date.
   `PanelDesign.commonGrowth_iff_separable` proves the equivalence with a positive
   product of group and period factors. `TWFEResidual.eps_eq_doubleDemeaned` and
   `TWFEResidual.proposition_one` prove the resulting claims.

   `GrowthTypo.time_invariance_insufficient` tests the wording on p. 29. Sizes are
   (1, 1, 1) and (1, 2, 4). Only the second group in the last period is treated.
   Each group has constant growth over time. Double demeaning nevertheless gives
   a nonzero weighted row sum for the first group, violating equation (5).

2. **Equal sizes in the illustration, p. 8.** Common growth suffices for the
   double-demeaning formula. The displayed numerical means and residuals use an
   additional size restriction. `Example.panel` takes every cell size to be one.
   `Example.unequal_residual` retains the same adoption paths and constant sizes over
   time, with size one in the first group and two in the second. It proves common
   growth and non-collinearity, yet the first group's last residual is 2/9 instead
   of 1/6.

## Conventions and side conditions

* **Panel, pp. 4–6.** The formalisation starts with cell means and a single binary
  treatment per cell. Positive real sizes permit the paper's positive observation
  counts. Positivity of each margin requires a nonempty type on the summed dimension.
  A treated cell suffices for positivity of the treated total. The ordered timeline
  `Fin n` begins at zero, so adjacent comparisons use `t.val + 1 < n`.
* **Regression 1, p. 6, footnotes 4–5.** The coefficient is the cell-level weighted
  Frisch–Waugh ratio. The residual exists for arbitrary positive sizes. No normalization
  of the separate dummy coefficients is required. `TWFEResidual.noncollinear_iff`
  identifies a nonzero residual with treatment lying outside the additive fixed effects
  space. This condition implies a treated cell and strict positivity of both regression
  and weight denominators. The decomposition and comparisons require it explicitly.
* **Conditional means, pp. 5–6, 28.** `ConditionalOutcomes.ofAdjacentMeans` takes the
  mean implication of independent groups in Assumption 3. For each group the untreated
  mean given the full treatment panel agrees with that given its own treatment path.
  Assumption 4 equates changes in the latter with unconditional changes. Assumption 5
  makes the unconditional changes common across groups. Lean derives the restriction for
  every date pair. It does not derive the first mean equality from independence of
  random vectors.
* **Unconditional Theorem 1, pp. 7, 28–29.** On a probability space the conditioning
  σ-algebra is a sub-σ-algebra of the ambient one. Non-collinearity holds almost surely.
  The conditional effect arrays agree a.e. with conditional expectations. Each cell effect
  and its weighted contribution are integrable, and each treatment-masked coefficient
  is a.e. strongly measurable with respect to the conditioning information.
  `theorem_one_unconditional` takes an integrable estimator with conditional mean (4)
  a.e. In `theorem_one_from_outcomes`, the random outcomes and their loaded contributions
  are integrable, the loadings are a.e. strongly measurable and the outcome means are
  identified a.e. This gives (4) by linearity and the pull-out property. In either
  formulation the last step uses `MeasureTheory.integral_condExp`. Fixed sizes are
  obtained by keeping the size field of the random design constant across realizations.
* **Weight conventions, pp. 7–11.** `w` divides the residual by its treated mean.
  `W` multiplies `w` by the cell size divided by the treated total. Only treated cells
  contribute to Theorem 1. In the equal-size example their coefficients are 1/2, 1 and
  −1/2, while their normalized residuals are 3/2, 3 and −3/2. Corollary 1(1) uses the
  dispersion of `w`. The division bound and the attaining construction require positive
  dispersion. The zero-dispersion case gives equality with the conditional ATT.
