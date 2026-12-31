/-
Copyright (c) 2026 LeanEconometrics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanEconometrics contributors
-/
import CDHTwoWayFixedEffects.Decomposition
import CDHTwoWayFixedEffects.Monotonicity
import Mathlib.Tactic.FinCases

/-!
# A negative coefficient with positive treatment effects

de Chaisemartin and D'Haultfœuille (2020), arXiv v7, pp. 8–9. Group 0 adopts in
period 2 and group 1 in period 1, indexing from zero. Each treated cell has one third
of the treated observations. Thus the regression coefficients on the cell effects
are one third of the normalized residuals.
-/

namespace CDH.Example

/-- The two adoption paths on p. 8, with one observation in each cell. -/
noncomputable def panel : PanelDesign (Fin 2) (Fin 3) where
  N := fun _ _ ↦ 1
  D := ![![0, 0, 1], ![0, 1, 1]]
  pos := fun _ _ ↦ one_pos
  binary := by
    intro g t
    fin_cases g <;> fin_cases t <;> norm_num

/-- The paths satisfy Assumption 6 (p. 9). -/
theorem staggered : panel.Staggered := by
  intro g t h
  fin_cases t
  · fin_cases g <;> norm_num [panel]
  · fin_cases g <;> norm_num [panel]
  · exact (Nat.lt_irrefl 3 h).elim

/-- Constant cell sizes satisfy the size condition in Proposition 1 (p. 9). -/
theorem separable : panel.Separable :=
  ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ one_pos, fun _ ↦ one_pos, fun _ _ ↦ (one_mul 1).symm⟩

/-- The fitted residuals supplied by the two-way demeaning formula. -/
noncomputable def fit : TWFEResidual panel := panel.separableResidual separable

/-- All six residuals, including the three treated entries on p. 8. -/
theorem residuals :
    fit.eps = ![![1 / 6, -1 / 3, 1 / 6], ![-1 / 6, 1 / 3, -1 / 6]] := by
  funext g t
  rw [fit.eps_eq_doubleDemeaned separable]
  fin_cases g <;> fin_cases t <;>
    norm_num [PanelDesign.groupMean, PanelDesign.periodMean, PanelDesign.grandMean,
      PanelDesign.groupTotal, PanelDesign.periodTotal, PanelDesign.total, panel,
      Fin.sum_univ_two, Fin.sum_univ_three]

/-- Non-collinearity (p. 6, footnote 4) holds in this example. -/
theorem noncollinear : fit.Noncollinear := by
  refine ⟨0, 2, ?_⟩
  norm_num [residuals]

/-- The number of treated observations on p. 8. -/
theorem treated_total : panel.treatedTotal = 3 := by
  norm_num [PanelDesign.treatedTotal, panel, Fin.sum_univ_two, Fin.sum_univ_three]

/-- The average residual across treated observations (p. 7). -/
theorem denominator : fit.denom = 1 / 9 := by
  unfold TWFEResidual.denom PanelDesign.share
  rw [treated_total, residuals]
  norm_num [panel, Fin.sum_univ_two, Fin.sum_univ_three]

/-- Normalized residuals on the three treated cells, in the order on p. 8. -/
theorem weights :
    fit.w 0 2 = 3 / 2 ∧ fit.w 1 1 = 3 ∧ fit.w 1 2 = -3 / 2 := by
  norm_num [TWFEResidual.w, denominator, residuals]

/-- The coefficients multiplying the three treatment effects on p. 8. -/
theorem effective_weights :
    fit.W 0 2 = 1 / 2 ∧ fit.W 1 1 = 1 ∧ fit.W 1 2 = -1 / 2 := by
  unfold TWFEResidual.W PanelDesign.share
  rw [treated_total, weights.1, weights.2.1, weights.2.2]
  norm_num [panel]

/-- Both normalizations give a negative weight to the early adopter in the last period. -/
theorem negative_weights : fit.W 1 2 < 0 ∧ fit.w 1 2 < 0 := by
  rw [effective_weights.2.2, weights.2.2]
  norm_num

variable (M : ConditionalOutcomes panel)

/-- Theorem 1 specialized to the example on p. 8, allowing arbitrary effect heterogeneity. -/
theorem decomposition :
    fit.beta M = 1 / 2 * M.Delta_cond 0 2 + M.Delta_cond 1 1 - 1 / 2 * M.Delta_cond 1 2 := by
  rw [fit.decomposition noncollinear M]
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, PanelDesign.mass, PanelDesign.share,
    treated_total, weights.1, weights.2.1, weights.2.2]
  norm_num [panel]
  ring

/-- The early adopter against the untreated group (p. 9). -/
noncomputable def did₁ : ℝ :=
  M.Y_cond 1 1 - M.Y_cond 1 0 - (M.Y_cond 0 1 - M.Y_cond 0 0)

/-- The late adopter against the already-treated group (p. 9). -/
noncomputable def did₂ : ℝ :=
  M.Y_cond 0 2 - M.Y_cond 0 1 - (M.Y_cond 1 2 - M.Y_cond 1 1)

/-- In the first comparison the control is untreated in both periods. -/
theorem did₁_eq : did₁ M = M.Delta_cond 1 1 := by
  unfold did₁
  rw [M.lemma_one 1 0 1 0]
  norm_num [panel]

/-- The second comparison subtracts the change in the control group's treatment effect. -/
theorem did₂_eq :
    did₂ M = M.Delta_cond 0 2 - (M.Delta_cond 1 2 - M.Delta_cond 1 1) := by
  unfold did₂
  rw [M.lemma_one 0 1 2 1]
  norm_num [panel]

/-- The FE coefficient equals the average of the two outcome comparisons on p. 9. -/
theorem did_decomposition : fit.beta M = (did₁ M + did₂ M) / 2 := by
  rw [decomposition, did₁_eq, did₂_eq]
  ring

/-- The effect jumps from 1 to 4 for the early adopter (p. 8). -/
noncomputable def reversal : ConditionalOutcomes panel :=
  ConditionalOutcomes.ofEffects panel ![![0, 0, 1], ![0, 1, 4]]

/-- Every treated cell has a strictly positive effect in the example on p. 8. -/
theorem positive_effects (g : Fin 2) (t : Fin 3) (h : panel.D g t = 1) :
    0 < reversal.Delta_cond g t := by
  fin_cases g <;> fin_cases t <;> norm_num [panel, reversal, ConditionalOutcomes.ofEffects] at *

/-- The treated mean is 2 and the FE coefficient is −1/2 (p. 8). -/
theorem sign_reversal :
    panel.att reversal.Delta_cond = 2 ∧ 0 < panel.att reversal.Delta_cond ∧
    fit.beta reversal = -1 / 2 ∧ fit.beta reversal < 0 := by
  rw [decomposition]
  unfold PanelDesign.att PanelDesign.mass PanelDesign.share
  rw [treated_total]
  norm_num [panel, reversal, ConditionalOutcomes.ofEffects, Fin.sum_univ_two, Fin.sum_univ_three]

open MeasureTheory
open scoped MeasureTheory

/-- Unconditional sign reversal on p. 8. The deterministic cell outcomes satisfy the
integrability, measurability and conditional-mean hypotheses of Theorem 1 on any probability
space. Both expectations are negative despite positive effects in every treated cell. -/
theorem sign_reversal_unconditional {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (hm : m ≤ mΩ) :
    (∫ _ : Ω, fit.coefficient reversal.Y_cond ∂μ) = -1 / 2 ∧
    (∫ _ : Ω, ∑ g, ∑ t with panel.D g t = 1, fit.W g t * reversal.Delta_cond g t ∂μ) =
      -1 / 2 := by
  have h := theorem_one_from_outcomes (μ := μ) hm
    (fun _ ↦ panel) (fun _ ↦ fit) (fun _ ↦ reversal)
    (fun g t _ ↦ reversal.Y_cond g t) (fun g t _ ↦ reversal.Delta_cond g t)
    (Filter.Eventually.of_forall fun _ ↦ noncollinear)
    (fun _ _ ↦ integrable_const _)
    (fun _ _ ↦ Filter.EventuallyEq.of_eq (condExp_const hm _))
    (fun _ _ ↦ stronglyMeasurable_const.aestronglyMeasurable)
    (fun _ _ ↦ integrable_const _)
    (fun _ _ ↦ integrable_const _)
    (fun _ _ ↦ Filter.EventuallyEq.of_eq (condExp_const hm _))
    (fun _ _ ↦ stronglyMeasurable_const.aestronglyMeasurable)
    (fun _ _ ↦ integrable_const _)
  have value : (∫ _ : Ω, fit.coefficient reversal.Y_cond ∂μ) = -1 / 2 := by
    rw [integral_const, probReal_univ, one_smul]
    exact sign_reversal.2.2.1
  exact ⟨value, h.symm.trans value⟩

/-- Homogeneous unit effects give the coefficient and ATT in the last case on p. 8. -/
theorem homogeneous :
    fit.beta (ConditionalOutcomes.ofEffects panel (fun _ _ ↦ 1)) = 1 ∧
    panel.att (fun _ _ ↦ 1) = 1 :=
  fit.homogeneous noncollinear _ 1 (fun _ _ _ ↦ rfl)

/-- Varying group sizes while maintaining constant growth across groups. -/
noncomputable def unequal : PanelDesign (Fin 2) (Fin 3) where
  N := fun g _ ↦ if g = 0 then 1 else 2
  D := panel.D
  pos := by
    intro g t
    split <;> norm_num
  binary := panel.binary

/-- The numerical residuals on p. 8 need more than the stated growth condition. -/
theorem unequal_residual :
    unequal.CommonGrowth ∧ ∃ R : TWFEResidual unequal,
      R.Noncollinear ∧ R.eps 0 2 = 2 / 9 ∧ R.eps 0 2 ≠ 1 / 6 := by
  have hs : unequal.Separable := by
    refine ⟨fun g ↦ unequal.N g 0, fun _ ↦ 1, fun g ↦ unequal.pos g 0, fun _ ↦ one_pos, ?_⟩
    exact fun g _ ↦ (mul_one (unequal.N g 0)).symm
  let R := unequal.separableResidual hs
  have h : R.eps 0 2 = 2 / 9 := by
    rw [R.eps_eq_doubleDemeaned hs]
    norm_num [PanelDesign.groupMean, PanelDesign.periodMean, PanelDesign.grandMean,
      PanelDesign.groupTotal, PanelDesign.periodTotal, PanelDesign.total, unequal, panel,
      Fin.sum_univ_two, Fin.sum_univ_three]
  refine ⟨unequal.commonGrowth_iff_separable.mpr hs, R, ⟨0, 2, ?_⟩, h, ?_⟩ <;> norm_num [h]

end CDH.Example
