/-
Copyright (c) 2026 LeanEconometrics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanEconometrics contributors
-/
import CDHTwoWayFixedEffects.Residuals
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Conditional decomposition of the two-way fixed effects coefficient

de Chaisemartin and D'Haultfœuille (2020), arXiv v7, Theorem 1 and footnote 7 (p. 7),
Lemma 1 and equations (4)–(10) (Appendix A, pp. 28–29). Conditional means are evaluated
at a fixed realization of the full treatment panel.
-/

noncomputable section

namespace CDH

variable {G T : Type*} [Fintype G] [Fintype T] [DecidableEq G] [DecidableEq T]
variable {P : PanelDesign G T}

/-- Conditional cell means. Assumptions 1–2 are in `P`. The restriction `common` is the
joint conditional-mean implication of Assumptions 3–5 (pp. 5–6), derived below. -/
structure ConditionalOutcomes (P : PanelDesign G T) where
  Y0_cond : G → T → ℝ
  Delta_cond : G → T → ℝ
  Y_cond : G → T → ℝ
  observed : ∀ g t, Y_cond g t = Y0_cond g t + P.D g t * Delta_cond g t
  common : ∀ g g' t t', Y0_cond g t - Y0_cond g t' = Y0_cond g' t - Y0_cond g' t'

namespace ConditionalOutcomes

/-- The mean restrictions used in the proof of Lemma 1 (p. 28). Under Assumption 3,
conditioning on the full panel or just group `g` gives the same untreated mean.
Assumption 4 takes changes back to unconditional means. Assumption 5 equates those
changes across groups. Here the changes span any pair of dates. -/
def ofMeans (P : PanelDesign G T) (full own uncond effects : G → T → ℝ)
    (independent : ∀ g t, full g t = own g t)
    (exogenous : ∀ g t s, own g t - own g s = uncond g t - uncond g s)
    (trends : ∀ g g' t s, uncond g t - uncond g s = uncond g' t - uncond g' s) :
    ConditionalOutcomes P where
  Y0_cond := full
  Delta_cond := effects
  Y_cond g t := full g t + P.D g t * effects g t
  observed _ _ := rfl
  common g g' t s := by
    simp only [independent, exogenous]
    exact trends g g' t s

/-- Equality of consecutive changes suffices for equality of all changes (pp. 6, 28). -/
theorem changes_of_adjacent {n : ℕ} (x y : Fin n → ℝ)
    (h : ∀ (t : Fin n) (ht : t.val + 1 < n),
      x ⟨t.val + 1, ht⟩ - x t = y ⟨t.val + 1, ht⟩ - y t) :
    ∀ t s, x t - x s = y t - y s := by
  cases n with
  | zero => exact fun t ↦ Fin.elim0 t
  | succ n =>
    have base (t : Fin (n + 1)) : x t - x 0 = y t - y 0 := by
      induction t using Fin.induction with
      | zero => simp
      | succ i ih =>
        have step : x i.succ - x i.castSucc = y i.succ - y i.castSucc :=
          h i.castSucc i.succ.isLt
        linarith only [step, ih]
    intro t s
    linarith only [base t, base s]

/-- Construct the model using just the adjacent-date restrictions of Assumptions 4–5
(p. 6) and the conditional-mean implication of Assumption 3 (p. 5). -/
def ofAdjacentMeans {n : ℕ} (P : PanelDesign G (Fin n))
    (full own uncond effects : G → Fin n → ℝ)
    (independent : ∀ g t, full g t = own g t)
    (exogenous : ∀ g (t : Fin n) (ht : t.val + 1 < n),
      own g ⟨t.val + 1, ht⟩ - own g t = uncond g ⟨t.val + 1, ht⟩ - uncond g t)
    (trends : ∀ g g' (t : Fin n) (ht : t.val + 1 < n),
      uncond g ⟨t.val + 1, ht⟩ - uncond g t = uncond g' ⟨t.val + 1, ht⟩ - uncond g' t) :
    ConditionalOutcomes P :=
  ofMeans P full own uncond effects independent
    (fun g ↦ changes_of_adjacent _ _ (exogenous g))
    (fun g g' ↦ changes_of_adjacent _ _ (trends g g'))

/-- Realize any effects with identically zero untreated outcomes. -/
def ofEffects (P : PanelDesign G T) (X : G → T → ℝ) : ConditionalOutcomes P where
  Y0_cond := 0
  Delta_cond := X
  Y_cond g t := P.D g t * X g t
  observed _ _ := (zero_add _).symm
  common _ _ _ _ := rfl

variable (M : ConditionalOutcomes P)

/-- Vary effects, keeping the untreated potential outcomes and design fixed. -/
def withEffects (X : G → T → ℝ) : ConditionalOutcomes P where
  Y0_cond := M.Y0_cond
  Delta_cond := X
  Y_cond g t := M.Y0_cond g t + P.D g t * X g t
  observed _ _ := rfl
  common := M.common

/-- Lemma 1 (p. 28), the conditional difference in differences for any four indices. -/
theorem lemma_one (g g' : G) (t t' : T) :
    M.Y_cond g t - M.Y_cond g t' - (M.Y_cond g' t - M.Y_cond g' t') =
      P.D g t * M.Delta_cond g t - P.D g t' * M.Delta_cond g t' -
        (P.D g' t * M.Delta_cond g' t - P.D g' t' * M.Delta_cond g' t') := by
  simp only [M.observed]
  linarith only [M.common g g' t t']

end ConditionalOutcomes

/-- Conditional ATT for a table of conditional cell effects, (2) and pp. 7, 10. -/
def PanelDesign.att (Q : PanelDesign G T) (X : G → T → ℝ) : ℝ :=
  ∑ g, ∑ t, Q.mass g t * X g t

/-- The conditional ATT as an explicit sum over treated cells (p. 7). -/
theorem PanelDesign.att_eq_treated (Q : PanelDesign G T) (X : G → T → ℝ) :
    Q.att X = ∑ g, ∑ t with Q.D g t = 1, Q.share g t * X g t := by
  rw [← Q.sum_treated (fun g t ↦ Q.share g t * X g t)]
  simp only [PanelDesign.att, PanelDesign.mass, mul_assoc]

namespace TWFEResidual

variable {Q : PanelDesign G T} (R : TWFEResidual Q)

/-- Frisch–Waugh coefficient of an outcome table in Regression 1 (pp. 6, 28). -/
def coefficient (Y : G → T → ℝ) : ℝ :=
  (∑ g, ∑ t, Q.N g t * R.eps g t * Y g t) / (∑ g, ∑ t, Q.N g t * R.eps g t * Q.D g t)

/-- Coefficient multiplying each outcome in the Frisch–Waugh formula (4), p. 28. -/
def loading (g : G) (t : T) : ℝ :=
  Q.N g t * R.eps g t / (∑ i, ∑ j, Q.N i j * R.eps i j * Q.D i j)

/-- Linearity of Regression 1 in the outcome table for a given design. -/
theorem coefficient_eq_sum (Y : G → T → ℝ) :
    R.coefficient Y = ∑ g, ∑ t, R.loading g t * Y g t := by
  simp only [coefficient, loading, Finset.sum_div, div_mul_eq_mul_div]

/-- Conditional estimand in equation (4), p. 28. -/
def beta (M : ConditionalOutcomes Q) : ℝ := R.coefficient M.Y_cond

/-- The untreated component vanishes under residual weighting, (5)–(8), p. 29. -/
theorem untreated_zero (h : R.Noncollinear) (M : ConditionalOutcomes Q) :
    ∑ g, ∑ t, Q.N g t * R.eps g t * M.Y0_cond g t = 0 := by
  obtain ⟨i, j, _⟩ := h
  have additive (g : G) (t : T) :
      M.Y0_cond g t = -M.Y0_cond i j + M.Y0_cond g j + M.Y0_cond i t := by
    linarith only [M.common g i t j]
  conv_lhs => enter [2, g, 2, t]; rw [additive g t]
  exact R.orthogonal _ (fun g ↦ M.Y0_cond g j) (M.Y0_cond i)

/-- The coefficient of a cell effect after dividing by the Frisch–Waugh denominator. -/
theorem mass_mul_w (h : R.Noncollinear) (g : G) (t : T) :
    Q.mass g t * R.w g t =
      Q.N g t * R.eps g t * Q.D g t / (∑ i, ∑ j, Q.N i j * R.eps i j * Q.D i j) := by
  rw [PanelDesign.mass, PanelDesign.share, w, R.denom_eq_cross]
  have ht := R.treatedTotal_pos h
  have hc := R.cross_pos h
  field_simp

/-- Theorem 1, footnote 7 (p. 7), equation (10) (p. 29), with zero mass off treatment. -/
theorem decomposition (h : R.Noncollinear) (M : ConditionalOutcomes Q) :
    R.beta M = ∑ g, ∑ t, Q.mass g t * R.w g t * M.Delta_cond g t := by
  unfold beta coefficient
  simp only [M.observed, mul_add, Finset.sum_add_distrib, R.untreated_zero h M, zero_add,
    Finset.sum_div, R.mass_mul_w h]
  refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  ring

/-- Theorem 1 in treated-cell notation, including the normalization (pp. 7, 29). -/
theorem theorem_one_conditional (h : R.Noncollinear) (M : ConditionalOutcomes Q) :
    R.beta M = (∑ g, ∑ t with Q.D g t = 1, R.W g t * M.Delta_cond g t) ∧
      ∑ g, ∑ t with Q.D g t = 1, R.W g t = 1 := by
  refine ⟨?_, R.sum_treated_W h⟩
  rw [R.decomposition h, ← Q.sum_treated (fun g t ↦ R.W g t * M.Delta_cond g t)]
  simp only [PanelDesign.mass, W, mul_assoc]

/-- With constant effects on treated cells, both conditional estimands equal that constant
(p. 8). The effects of untreated cells are unrestricted. -/
theorem homogeneous (h : R.Noncollinear) (M : ConditionalOutcomes Q) (c : ℝ)
    (hc : ∀ g t, Q.D g t = 1 → M.Delta_cond g t = c) :
    R.beta M = c ∧ Q.att M.Delta_cond = c := by
  have replace (f : G → T → ℝ) :
      (∑ g, ∑ t, Q.mass g t * f g t * M.Delta_cond g t) =
        (∑ g, ∑ t, Q.mass g t * f g t) * c := by
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    rcases Q.binary g t with hd | hd
    · simp [PanelDesign.mass, hd]
    · rw [hc g t hd]
  constructor
  · rw [R.decomposition h, replace, R.sum_mass_w h, one_mul]
  · simpa only [PanelDesign.att, mul_one, Q.sum_mass (R.treatedTotal_pos h), one_mul]
      using replace (fun _ _ ↦ 1)

/-- Conditional bias as the treated-population covariance (pp. 10–11, 30). -/
theorem bias (h : R.Noncollinear) (M : ConditionalOutcomes Q) :
    R.beta M - Q.att M.Delta_cond =
      ∑ g, ∑ t, Q.mass g t * (R.w g t - 1) * (M.Delta_cond g t - Q.att M.Delta_cond) := by
  have centered : (∑ g, ∑ t, Q.mass g t * (R.w g t - 1)) = 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, R.sum_mass_w h,
      Q.sum_mass (R.treatedTotal_pos h), sub_self]
  simp only [mul_sub (Q.mass _ _ * _), Finset.sum_sub_distrib, ← Finset.sum_mul,
    centered, zero_mul, sub_zero]
  rw [R.decomposition h]
  simp only [mul_sub, mul_one, sub_mul, Finset.sum_sub_distrib, PanelDesign.att]

/-- Unit weights on treated cells suffice for equality with the conditional ATT. -/
theorem unit_weights (h : R.Noncollinear) (M : ConditionalOutcomes Q)
    (hw : ∀ g t, Q.D g t = 1 → R.w g t = 1) : R.beta M = Q.att M.Delta_cond := by
  apply sub_eq_zero.mp
  rw [R.bias h]
  refine Finset.sum_eq_zero fun g _ ↦ Finset.sum_eq_zero fun t _ ↦ ?_
  rcases Q.binary g t with hd | hd
  · simp [PanelDesign.mass, hd]
  · simp [hw g t hd]

end TWFEResidual

end CDH

/-!
## Dispersion and the sharp bound at zero conditional ATT

de Chaisemartin and D'Haultfœuille (2020), arXiv v7, pp. 10–11 and Appendix A, p. 30.
Both standard deviations use the treated population shares. The covariance inequality
holds at any conditional ATT. For a fixed design and any proposed coefficient, a rescaling
of the centered weights attains the minimum dispersion compatible with zero conditional ATT.
-/

namespace CDH

open Finset

variable {G T : Type*} [Fintype G] [Fintype T] [DecidableEq G] [DecidableEq T]

/-- Standard deviation of the conditional effects over treated units (arXiv v7, p. 10). -/
def PanelDesign.sigmaDelta (P : PanelDesign G T) (X : G → T → ℝ) : ℝ :=
  Real.sqrt (∑ g, ∑ t, P.mass g t * (X g t - P.att X) ^ 2)

namespace TWFEResidual

variable {P : PanelDesign G T} (R : TWFEResidual P)

/-- Standard deviation of the normalized residual weights (arXiv v7, p. 10). -/
def sigmaW : ℝ :=
  Real.sqrt (∑ g, ∑ t, P.mass g t * (R.w g t - 1) ^ 2)

/-- The squared weight dispersion equals the second moment about one (arXiv v7, p. 10). -/
theorem sigmaW_sq : R.sigmaW ^ 2 = ∑ g, ∑ t, P.mass g t * (R.w g t - 1) ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun g _ ↦
    sum_nonneg fun t _ ↦ mul_nonneg (P.mass_nonneg g t) (sq_nonneg _))

/-- Only the weights of treated cells matter for zero dispersion (arXiv v7, pp. 10–11). -/
theorem sigmaW_eq_zero_iff (h : R.Noncollinear) :
    R.sigmaW = 0 ↔ ∀ g t, P.D g t = 1 → R.w g t = 1 := by
  have hp (g : G) (t : T) : 0 ≤ P.mass g t * (R.w g t - 1) ^ 2 :=
    mul_nonneg (P.mass_nonneg g t) (sq_nonneg _)
  rw [← sq_eq_zero_iff, R.sigmaW_sq,
    sum_eq_zero_iff_of_nonneg fun g _ ↦ sum_nonneg fun t _ ↦ hp g t]
  constructor
  · intro hz g t hd
    have he := (sum_eq_zero_iff_of_nonneg fun t _ ↦ hp g t).mp (hz g (mem_univ g)) t
      (mem_univ t)
    have hm := P.mass_pos (R.treatedTotal_pos h) hd
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left hm.ne'))
  · intro hw g _
    refine sum_eq_zero fun t _ ↦ ?_
    rcases P.binary g t with hd | hd
    · simp [PanelDesign.mass, hd]
    · simp [hw g t hd]

/-- Cauchy–Schwarz applied to the conditional bias (arXiv v7, Appendix A, p. 30). -/
theorem abs_bias_le (h : R.Noncollinear) (M : ConditionalOutcomes P) :
    |R.beta M - P.att M.Delta_cond| ≤ R.sigmaW * P.sigmaDelta M.Delta_cond := by
  have hp (g : G) (t : T) (x : ℝ) : 0 ≤ P.mass g t * x ^ 2 :=
    mul_nonneg (P.mass_nonneg g t) (sq_nonneg x)
  rw [R.bias h M, sigmaW, PanelDesign.sigmaDelta, ← Real.sqrt_mul
    (sum_nonneg fun g _ ↦ sum_nonneg fun t _ ↦ hp g t _)]
  apply Real.abs_le_sqrt
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun g _ ↦ sum_nonneg fun t _ ↦ hp g t _)
    (fun g _ ↦ sum_nonneg fun t _ ↦ hp g t _) fun g _ ↦ ?_
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun t _ ↦ hp g t _) (fun t _ ↦ hp g t _) fun t _ ↦ ?_
  exact le_of_eq (by ring)

/-- With no weight dispersion the conditional estimand equals the ATT (arXiv v7, p. 10). -/
theorem beta_eq_att_of_sigmaW_zero (h : R.Noncollinear) (M : ConditionalOutcomes P)
    (hw : R.sigmaW = 0) : R.beta M = P.att M.Delta_cond := by
  have hb := R.abs_bias_le h M
  rw [hw, zero_mul] at hb
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hb)

/-- Corollary 1(1), product bound at zero conditional ATT (arXiv v7, pp. 11, 30). -/
theorem abs_beta_le (h : R.Noncollinear) (M : ConditionalOutcomes P)
    (ha : P.att M.Delta_cond = 0) :
    |R.beta M| ≤ R.sigmaW * P.sigmaDelta M.Delta_cond := by
  simpa only [ha, sub_zero] using R.abs_bias_le h M

/-- Corollary 1(1), lower bound on effect dispersion (arXiv v7, pp. 11, 30). -/
theorem sigmaDelta_lower_bound (h : R.Noncollinear) (M : ConditionalOutcomes P)
    (hw : 0 < R.sigmaW) (ha : P.att M.Delta_cond = 0) :
    |R.beta M| / R.sigmaW ≤ P.sigmaDelta M.Delta_cond := by
  rw [div_le_iff₀ hw, mul_comm]
  exact R.abs_beta_le h M ha

/-- The attaining effects for a target coefficient `b` (arXiv v7, Appendix A, p. 30). -/
def sharpEffects (b : ℝ) (g : G) (t : T) : ℝ :=
  b * (R.w g t - 1) / R.sigmaW ^ 2

/-- Centering the weights gives the required zero ATT (arXiv v7, Appendix A, p. 30). -/
theorem sharpEffects_att (h : R.Noncollinear) (b : ℝ) : P.att (R.sharpEffects b) = 0 := by
  calc
    _ = b / R.sigmaW ^ 2 * ((∑ g, ∑ t, P.mass g t * R.w g t) - ∑ g, ∑ t, P.mass g t) := by
      simp only [PanelDesign.att, sharpEffects, ← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun g _ ↦ sum_congr rfl fun t _ ↦ ?_
      ring
    _ = 0 := by rw [R.sum_mass_w h, P.sum_mass (R.treatedTotal_pos h), sub_self, mul_zero]

/-- Corollary 1(1), exact attainment (arXiv v7, pp. 11, 30). Replacing the effects leaves the
untreated outcomes unchanged and realizes all three restrictions simultaneously. -/
theorem sharp_attainment (h : R.Noncollinear) (M : ConditionalOutcomes P)
    (hw : 0 < R.sigmaW) (b : ℝ) :
    P.att (R.sharpEffects b) = 0 ∧ R.beta (M.withEffects (R.sharpEffects b)) = b ∧
      P.sigmaDelta (R.sharpEffects b) = |b| / R.sigmaW := by
  have ha := R.sharpEffects_att h b
  refine ⟨ha, ?_, ?_⟩
  · have hb := R.bias h (M.withEffects (R.sharpEffects b))
    change R.beta _ - P.att (R.sharpEffects b) = ∑ g, ∑ t, P.mass g t * (R.w g t - 1) *
      (R.sharpEffects b g t - P.att (R.sharpEffects b)) at hb
    simp only [ha, sub_zero] at hb
    rw [hb]
    calc
      _ = b / R.sigmaW ^ 2 * ∑ g, ∑ t, P.mass g t * (R.w g t - 1) ^ 2 := by
        simp only [sharpEffects, mul_sum]
        refine sum_congr rfl fun g _ ↦ sum_congr rfl fun t _ ↦ ?_
        ring
      _ = b := by rw [← R.sigmaW_sq, div_mul_cancel₀ _ (sq_pos_of_pos hw).ne']
  · rw [PanelDesign.sigmaDelta, ha, ← Real.sqrt_sq_eq_abs b, ← Real.sqrt_sq hw.le,
      ← Real.sqrt_div (sq_nonneg b)]
    apply congrArg Real.sqrt
    calc
      _ = (b / R.sigmaW ^ 2) ^ 2 * ∑ g, ∑ t, P.mass g t * (R.w g t - 1) ^ 2 := by
        simp only [sharpEffects, sub_zero, mul_sum]
        refine sum_congr rfl fun g _ ↦ sum_congr rfl fun t _ ↦ ?_
        ring
      _ = b ^ 2 / R.sigmaW ^ 2 := by rw [← R.sigmaW_sq]; field_simp

/-- Corollary 1(1), minimum dispersion at fixed coefficient and zero conditional ATT
(arXiv v7, pp. 10–11 and Appendix A, p. 30). -/
theorem corollary_one (h : R.Noncollinear) (M : ConditionalOutcomes P) (hw : 0 < R.sigmaW) :
    IsLeast {s | ∃ L : ConditionalOutcomes P, P.att L.Delta_cond = 0 ∧ R.beta L = R.beta M ∧
      P.sigmaDelta L.Delta_cond = s} (|R.beta M| / R.sigmaW) := by
  refine ⟨⟨M.withEffects (R.sharpEffects (R.beta M)), R.sharp_attainment h M hw _⟩, ?_⟩
  rintro _ ⟨L, ha, hb, rfl⟩
  rw [← hb]
  exact R.sigmaDelta_lower_bound h L hw ha

end TWFEResidual

end CDH

/-!
## The unconditional expectation in Theorem 1

de Chaisemartin and D'Haultfœuille (2020), arXiv v7, pp. 6–7 and 28–29.
The sub-σ-algebra `m` carries the treatment information. Cell effects and the treatment
panel may both be random. We condition the products using the pull-out property, then
apply the law of iterated expectations to the difference of two integrable variables.
-/

namespace CDH

open MeasureTheory Filter
open scoped MeasureTheory

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- Conditional expectation of a finite sum, allowing chosen versions of the conditional
means on the right. -/
theorem condExp_sum_eq {ι : Type*} [Fintype ι] {X Y : ι → Ω → ℝ}
    (hi : ∀ i, Integrable (X i) μ) (he : ∀ i, μ[X i | m] =ᵐ[μ] Y i) :
    μ[fun ω ↦ ∑ i, X i ω | m] =ᵐ[μ] fun ω ↦ ∑ i, Y i ω := by
  have hs := condExp_finsetSum (s := Finset.univ) (f := X) (fun i _ ↦ hi i) m
  rw [show (fun ω ↦ ∑ i, X i ω) = ∑ i, X i by ext; simp only [Finset.sum_apply]]
  refine hs.trans ?_
  filter_upwards [ae_all_iff.mpr he] with ω hω
  simp only [Finset.sum_apply, hω]

variable {G T : Type*} [Fintype G] [Fintype T]

/-- Pull design-measurable coefficients through the conditional expectation in each cell.
The conclusion applies both to Regression 1 and to the weighted sum of effects (p. 7). -/
theorem condExp_panel {A X Y : G → T → Ω → ℝ}
    (ha : ∀ g t, AEStronglyMeasurable[m] (A g t) μ)
    (hi : ∀ g t, Integrable (X g t) μ) (hp : ∀ g t, Integrable (A g t * X g t) μ)
    (he : ∀ g t, μ[X g t | m] =ᵐ[μ] Y g t) :
    μ[fun ω ↦ ∑ g, ∑ t, A g t ω * X g t ω | m] =ᵐ[μ]
      fun ω ↦ ∑ g, ∑ t, A g t ω * Y g t ω := by
  refine condExp_sum_eq (X := fun g ω ↦ ∑ t, A g t ω * X g t ω)
    (Y := fun g ω ↦ ∑ t, A g t ω * Y g t ω) ?_ ?_
  · exact fun g ↦ integrable_finsetSum _ (f := fun t ↦ A g t * X g t) fun t _ ↦ hp g t
  intro g
  refine condExp_sum_eq (X := fun t ↦ A g t * X g t) (Y := fun t ↦ A g t * Y g t)
    (hp g) fun t ↦ ?_
  exact (condExp_mul_of_aestronglyMeasurable_left (ha g t) (hp g t) (hi g t)).trans
    (EventuallyEq.rfl.mul (he g t))

/-- Law of iterated expectations for a pair with equal conditional means (p. 29). -/
theorem integral_eq_of_condExp_eq [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {X Y : Ω → ℝ}
    (hx : Integrable X μ) (hy : Integrable Y μ) (he : μ[X | m] =ᵐ[μ] μ[Y | m]) :
    ∫ ω, X ω ∂μ = ∫ ω, Y ω ∂μ := by
  rw [← sub_eq_zero, ← integral_sub' hx hy, ← integral_condExp (f := X - Y) hm]
  have hz : μ[X - Y | m] =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
    filter_upwards [condExp_sub hx hy m, he] with ω hs hω
    rw [hs, Pi.sub_apply, hω, sub_self]
  rw [integral_congr_ae hz, integral_zero]

variable [DecidableEq G] [DecidableEq T]

/-- Theorem 1, unconditional (p. 7). Given the a.e. interpretation (4) of the conditional
regression and the conditional cell effects, derive (10) and integrate. The integrand in
the conclusion uses the original random effects. -/
theorem theorem_one_unconditional [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    (P : Ω → PanelDesign G T) (R : ∀ ω, TWFEResidual (P ω))
    (M : ∀ ω, ConditionalOutcomes (P ω)) (betaHat : Ω → ℝ) (Δ : G → T → Ω → ℝ)
    (hn : ∀ᵐ ω ∂μ, (R ω).Noncollinear)
    (hb : Integrable betaHat μ) (hbcond : μ[betaHat | m] =ᵐ[μ] fun ω ↦ (R ω).beta (M ω))
    (hi : ∀ g t, Integrable (Δ g t) μ)
    (he : ∀ g t, μ[Δ g t | m] =ᵐ[μ] fun ω ↦ (M ω).Delta_cond g t)
    (ha : ∀ g t, AEStronglyMeasurable[m] (fun ω ↦ (P ω).mass g t * (R ω).w g t) μ)
    (hp : ∀ g t, Integrable (fun ω ↦ (P ω).mass g t * (R ω).w g t * Δ g t ω) μ) :
    ∫ ω, betaHat ω ∂μ =
      ∫ ω, ∑ g, ∑ t with (P ω).D g t = 1, (R ω).W g t * Δ g t ω ∂μ := by
  let A := fun g t ω ↦ (P ω).mass g t * (R ω).w g t
  let Z := fun ω ↦ ∑ g, ∑ t, A g t ω * Δ g t ω
  have hZ : Integrable Z μ := by
    refine integrable_finsetSum _ (f := fun g ω ↦ ∑ t, A g t ω * Δ g t ω) fun g _ ↦ ?_
    exact integrable_finsetSum _ (f := fun t ↦ A g t * Δ g t) fun t _ ↦ hp g t
  have hcond := condExp_panel (A := A) (X := Δ) (Y := fun g t ω ↦ (M ω).Delta_cond g t)
    ha hi hp he
  calc
    _ = ∫ ω, Z ω ∂μ := by
      refine integral_eq_of_condExp_eq hm hb hZ (hbcond.trans (EventuallyEq.trans ?_ hcond.symm))
      filter_upwards [hn] with ω hω
      exact (R ω).decomposition hω (M ω)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with ω
      rw [← (P ω).sum_treated (fun g t ↦ (R ω).W g t * Δ g t ω)]
      simp only [Z, A, PanelDesign.mass, TWFEResidual.W, mul_assoc]

/-- A version of Theorem 1 starting with random cell outcomes. Here even (4), the a.e.
conditional formula for the estimator in Regression 1, follows from the cell means and
measurability of the regression coefficients (pp. 6–7, 28–29). -/
theorem theorem_one_from_outcomes [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    (P : Ω → PanelDesign G T) (R : ∀ ω, TWFEResidual (P ω))
    (M : ∀ ω, ConditionalOutcomes (P ω)) (Y Δ : G → T → Ω → ℝ)
    (hn : ∀ᵐ ω ∂μ, (R ω).Noncollinear)
    (hy : ∀ g t, Integrable (Y g t) μ)
    (hyc : ∀ g t, μ[Y g t | m] =ᵐ[μ] fun ω ↦ (M ω).Y_cond g t)
    (hl : ∀ g t, AEStronglyMeasurable[m] (fun ω ↦ (R ω).loading g t) μ)
    (hly : ∀ g t, Integrable (fun ω ↦ (R ω).loading g t * Y g t ω) μ)
    (hi : ∀ g t, Integrable (Δ g t) μ)
    (he : ∀ g t, μ[Δ g t | m] =ᵐ[μ] fun ω ↦ (M ω).Delta_cond g t)
    (ha : ∀ g t, AEStronglyMeasurable[m] (fun ω ↦ (P ω).mass g t * (R ω).w g t) μ)
    (hp : ∀ g t, Integrable (fun ω ↦ (P ω).mass g t * (R ω).w g t * Δ g t ω) μ) :
    ∫ ω, (R ω).coefficient (fun g t ↦ Y g t ω) ∂μ =
      ∫ ω, ∑ g, ∑ t with (P ω).D g t = 1, (R ω).W g t * Δ g t ω ∂μ := by
  refine theorem_one_unconditional hm P R M _ Δ hn ?_ ?_ hi he ha hp
  · simp_rw [TWFEResidual.coefficient_eq_sum]
    refine integrable_finsetSum _
      (f := fun g ω ↦ ∑ t, (R ω).loading g t * Y g t ω) fun g _ ↦ ?_
    exact integrable_finsetSum _ (f := fun t ω ↦ (R ω).loading g t * Y g t ω) fun t _ ↦ hly g t
  · simp_rw [TWFEResidual.beta, TWFEResidual.coefficient_eq_sum]
    exact condExp_panel (A := fun g t ω ↦ (R ω).loading g t) (X := Y)
      (Y := fun g t ω ↦ (M ω).Y_cond g t) hl hy hly hyc

end CDH
