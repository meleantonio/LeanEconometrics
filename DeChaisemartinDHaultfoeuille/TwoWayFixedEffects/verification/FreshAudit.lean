import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases
set_option autoImplicit false

/-
Copyright (c) 2026 LeanEconometrics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanEconometrics contributors
-/

/-!
# Balanced panels and sharp treatment

de Chaisemartin and D'Haultfœuille (2020), arXiv v7, pp. 5–7.
The cell is the unit of aggregation. Positive real sizes include the observation counts of
the paper. Products by the binary indicator implement sums over treated cells.
-/

noncomputable section

namespace CDH

/-- Assumptions 1 and 2 (p. 5). A single binary status is shared by a cell's observations. -/
structure PanelDesign (G T : Type*) [Fintype G] [Fintype T] [DecidableEq G] [DecidableEq T] where
  N : G → T → ℝ
  D : G → T → ℝ
  pos : ∀ g t, 0 < N g t
  binary : ∀ g t, D g t = 0 ∨ D g t = 1

namespace PanelDesign

variable {G T : Type*} [Fintype G] [Fintype T] [DecidableEq G] [DecidableEq T]
variable (P : PanelDesign G T)

theorem treatment_nonneg (g : G) (t : T) : 0 ≤ P.D g t := by
  rcases P.binary g t with h | h <;> simp [h]

/-- Total size of group `g` (p. 6). -/
def groupTotal (g : G) : ℝ := ∑ t, P.N g t

/-- Total size of period `t` (p. 6). -/
def periodTotal (t : T) : ℝ := ∑ g, P.N g t

/-- Number of observations in the panel (p. 4). -/
def total : ℝ := ∑ g, ∑ t, P.N g t

/-- Treated population size `N₁` (p. 7). -/
def treatedTotal : ℝ := ∑ g, ∑ t, P.N g t * P.D g t

/-- Within-group mean (p. 6). -/
def groupMean (X : G → T → ℝ) (g : G) : ℝ :=
  (∑ t, P.N g t * X g t) / P.groupTotal g

/-- Within-period mean (p. 6). -/
def periodMean (X : G → T → ℝ) (t : T) : ℝ :=
  (∑ g, P.N g t * X g t) / P.periodTotal t

/-- Mean over all observations (p. 6). -/
def grandMean (X : G → T → ℝ) : ℝ :=
  (∑ g, ∑ t, P.N g t * X g t) / P.total

theorem groupTotal_pos [Nonempty T] (g : G) : 0 < P.groupTotal g :=
  Finset.sum_pos (fun t _ ↦ P.pos g t) Finset.univ_nonempty

theorem periodTotal_pos [Nonempty G] (t : T) : 0 < P.periodTotal t :=
  Finset.sum_pos (fun g _ ↦ P.pos g t) Finset.univ_nonempty

theorem total_pos [Nonempty G] [Nonempty T] : 0 < P.total :=
  Finset.sum_pos (fun g _ ↦ P.groupTotal_pos g) Finset.univ_nonempty

theorem treatedTotal_nonneg : 0 ≤ P.treatedTotal :=
  Finset.sum_nonneg fun g _ ↦ Finset.sum_nonneg fun t _ ↦
    mul_nonneg (P.pos g t).le (P.treatment_nonneg g t)

theorem treatedTotal_pos (h : ∃ g t, P.D g t = 1) : 0 < P.treatedTotal := by
  obtain ⟨g, t, ht⟩ := h
  have hn (i : G) (j : T) := mul_nonneg (P.pos i j).le (P.treatment_nonneg i j)
  refine Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hn i j)
    ⟨g, Finset.mem_univ _, Finset.sum_pos' (fun j _ ↦ hn g j) ⟨t, Finset.mem_univ _, ?_⟩⟩
  rw [ht, mul_one]
  exact P.pos g t

/-- Cell size relative to the treated population, before restricting to treatment. -/
def share (g : G) (t : T) : ℝ := P.N g t / P.treatedTotal

/-- Share of treated observations in a cell (zero for untreated cells), equation (2), p. 7. -/
def mass (g : G) (t : T) : ℝ := P.D g t * P.share g t

theorem mass_nonneg (g : G) (t : T) : 0 ≤ P.mass g t :=
  mul_nonneg (P.treatment_nonneg g t) (div_nonneg (P.pos g t).le P.treatedTotal_nonneg)

theorem mass_pos {g : G} {t : T} (ht : 0 < P.treatedTotal) (hd : P.D g t = 1) :
    0 < P.mass g t := by
  rw [mass, hd, one_mul]
  exact div_pos (P.pos g t) ht

theorem sum_mass (ht : 0 < P.treatedTotal) : ∑ g, ∑ t, P.mass g t = 1 := by
  calc
    _ = P.treatedTotal / P.treatedTotal := by
      simp only [mass, share, treatedTotal, Finset.sum_div, ← mul_div_assoc, mul_comm]
    _ = 1 := div_self ht.ne'

/-- Multiplication by `D` agrees with restriction to the treated cells. -/
theorem sum_treated (X : G → T → ℝ) :
    ∑ g, ∑ t, P.D g t * X g t = ∑ g, ∑ t with P.D g t = 1, X g t := by
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rcases P.binary g t with h | h <;> simp [h]

end PanelDesign

end CDH

/-
Copyright (c) 2026 LeanEconometrics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanEconometrics contributors
-/

/-!
# Weighted regression on group and period fixed effects

de Chaisemartin and D'Haultfœuille (2020), arXiv v7, pp. 6–7 and Appendix A,
equations (4)–(9), pp. 28–29. No normalization of the coefficients is needed for
uniqueness of the residuals.
-/

noncomputable section

namespace CDH

variable {G T : Type*} [Fintype G] [Fintype T] [DecidableEq G] [DecidableEq T]

/-- The fitted additive effects and residual of treatment (p. 7), with both sets
of weighted normal equations (5) and (6) on p. 29. -/
structure TWFEResidual (P : PanelDesign G T) where
  alpha : ℝ
  gamma : G → ℝ
  lambda : T → ℝ
  eps : G → T → ℝ
  decomp : ∀ g t, P.D g t = alpha + gamma g + lambda t + eps g t
  groupFOC : ∀ g, ∑ t, P.N g t * eps g t = 0
  periodFOC : ∀ t, ∑ g, P.N g t * eps g t = 0

namespace TWFEResidual

variable {P : PanelDesign G T} (R : TWFEResidual P)

/-- Weighted orthogonality to every additive function, Appendix A, (5)–(7). -/
theorem orthogonal (a : ℝ) (b : G → ℝ) (c : T → ℝ) :
    ∑ g, ∑ t, P.N g t * R.eps g t * (a + b g + c t) = 0 := by
  have rows : ∑ g, ∑ t, P.N g t * R.eps g t * (a + b g) = 0 := by
    simp only [← Finset.sum_mul, R.groupFOC, zero_mul, Finset.sum_const_zero]
  have cols : ∑ g, ∑ t, P.N g t * R.eps g t * c t = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, R.periodFOC, zero_mul, Finset.sum_const_zero]
  simp only [mul_add, Finset.sum_add_distrib] at rows ⊢
  rw [rows, cols, add_zero]

/-- The Frisch–Waugh denominator in (4), p. 28, is the residual sum of squares. -/
theorem frisch_waugh :
    ∑ g, ∑ t, P.N g t * R.eps g t * P.D g t = ∑ g, ∑ t, P.N g t * R.eps g t ^ 2 := by
  have split (g : G) (t : T) :
      P.N g t * R.eps g t * P.D g t =
        P.N g t * R.eps g t * (R.alpha + R.gamma g + R.lambda t) +
          P.N g t * R.eps g t ^ 2 := by
    rw [R.decomp, mul_add, mul_assoc (P.N g t) (R.eps g t) (R.eps g t), sq]
  simp only [split, Finset.sum_add_distrib, R.orthogonal, zero_add]

/-- Differences of two residuals lie in the space of fixed effects. -/
theorem orthogonal_difference (S : TWFEResidual P) :
    ∑ g, ∑ t, P.N g t * R.eps g t * (R.eps g t - S.eps g t) = 0 := by
  have diff (g : G) (t : T) : R.eps g t - S.eps g t =
      S.alpha - R.alpha + (S.gamma g - R.gamma g) + (S.lambda t - R.lambda t) := by
    linarith only [R.decomp g t, S.decomp g t]
  simp_rw [diff]
  exact R.orthogonal _ (fun g ↦ S.gamma g - R.gamma g) (fun t ↦ S.lambda t - R.lambda t)

/-- A single nonzero entry makes the weighted sum of squares positive. -/
theorem weighted_sq_pos (X : G → T → ℝ) (h : ∃ g t, X g t ≠ 0) (Q : PanelDesign G T) :
    0 < ∑ g, ∑ t, Q.N g t * X g t ^ 2 := by
  obtain ⟨g, t, ht⟩ := h
  have hn (i : G) (j : T) := mul_nonneg (Q.pos i j).le (sq_nonneg (X i j))
  exact Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hn i j)
    ⟨g, Finset.mem_univ _, Finset.sum_pos' (fun j _ ↦ hn g j)
      ⟨t, Finset.mem_univ _, mul_pos (Q.pos g t) (sq_pos_of_ne_zero ht)⟩⟩

/-- Any two weighted fits give the same residual in every cell. -/
theorem unique (S : TWFEResidual P) : R.eps = S.eps := by
  by_contra h
  have ne : ∃ g t, R.eps g t - S.eps g t ≠ 0 := by
    by_contra! he
    exact h (funext fun g ↦ funext fun t ↦ sub_eq_zero.mp (he g t))
  have hp := weighted_sq_pos (fun g t ↦ R.eps g t - S.eps g t) ne P
  have split (g : G) (t : T) :
      P.N g t * (R.eps g t - S.eps g t) ^ 2 =
        P.N g t * R.eps g t * (R.eps g t - S.eps g t) +
        P.N g t * S.eps g t * (S.eps g t - R.eps g t) := by ring
  simp only [split, Finset.sum_add_distrib, orthogonal_difference, add_zero,
    lt_self_iff_false] at hp

/-- Footnote 4, p. 6, expressed as a nonzero residual somewhere in the panel. -/
def Noncollinear : Prop := ∃ g t, R.eps g t ≠ 0

theorem cross_pos (h : R.Noncollinear) : 0 < ∑ g, ∑ t, P.N g t * R.eps g t * P.D g t := by
  rw [R.frisch_waugh]
  exact weighted_sq_pos _ h P

theorem exists_treated (h : R.Noncollinear) : ∃ g t, P.D g t = 1 := by
  by_contra! hn
  have hz (g : G) (t : T) := (P.binary g t).resolve_right (hn g t)
  have hp := R.cross_pos h
  simp [hz] at hp

theorem treatedTotal_pos (h : R.Noncollinear) : 0 < P.treatedTotal :=
  P.treatedTotal_pos (R.exists_treated h)

/-- Mean residual among treated observations (p. 7). -/
def denom : ℝ := ∑ g, ∑ t, P.D g t * (P.share g t * R.eps g t)

/-- The denominator written as a sum over the treated cells, as on p. 7. -/
theorem denom_eq_treated :
    R.denom = ∑ g, ∑ t with P.D g t = 1, P.share g t * R.eps g t :=
  P.sum_treated (fun g t ↦ P.share g t * R.eps g t)

/-- Express the treated average residual using (9), Appendix A, p. 29. -/
theorem denom_eq_cross :
    R.denom = (∑ g, ∑ t, P.N g t * R.eps g t * P.D g t) / P.treatedTotal := by
  simp only [denom, PanelDesign.share, Finset.sum_div]
  refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  ring

theorem denom_eq_sq :
    R.denom = 1 / P.treatedTotal * ∑ g, ∑ t, P.N g t * R.eps g t ^ 2 := by
  rw [R.denom_eq_cross, R.frisch_waugh, div_eq_inv_mul, one_div]

theorem denom_pos (h : R.Noncollinear) : 0 < R.denom := by
  rw [R.denom_eq_cross]
  exact div_pos (R.cross_pos h) (R.treatedTotal_pos h)

/-- Normalized residual `w` in Theorem 1 (p. 7). -/
def w (g : G) (t : T) : ℝ := R.eps g t / R.denom

/-- Effective coefficient of a treated cell's effect, including its population share. -/
def W (g : G) (t : T) : ℝ := P.share g t * R.w g t

theorem W_div_share (h : R.Noncollinear) (g : G) (t : T) :
    R.W g t / P.share g t = R.w g t :=
  mul_div_cancel_left₀ _ (div_pos (P.pos g t) (R.treatedTotal_pos h)).ne'

/-- Weights sum to one on the treated cells (Theorem 1, p. 7). -/
theorem sum_W (h : R.Noncollinear) : ∑ g, ∑ t, P.D g t * R.W g t = 1 := by
  simp only [W, w, ← mul_div_assoc, ← Finset.sum_div]
  exact div_self (R.denom_pos h).ne'

theorem sum_mass_w (h : R.Noncollinear) : ∑ g, ∑ t, P.mass g t * R.w g t = 1 := by
  simp only [PanelDesign.mass, mul_assoc]
  exact R.sum_W h

theorem sum_treated_W (h : R.Noncollinear) : ∑ g, ∑ t with P.D g t = 1, R.W g t = 1 := by
  rw [← P.sum_treated, R.sum_W h]

end TWFEResidual

end CDH

/-!
## Existence of a weighted two-way fixed effects fit

de Chaisemartin and D'Haultfœuille (2020), arXiv v7, pp. 6–7 and Appendix A, p. 29.
The positive cell sizes make the weighted bilinear form nondegenerate on every subspace
of cell arrays. On the space of additive functions, finite-dimensional duality therefore
gives the fitted values without requiring any rank condition on the dummy variables.
-/

namespace CDH

/-- Additive functions of group and period. A constant can be absorbed into either term. -/
def fixedEffects (G T : Type*) : Submodule ℝ (G → T → ℝ) where
  carrier := {X | ∃ (b : G → ℝ) (c : T → ℝ), X = fun g t ↦ b g + c t}
  zero_mem' := ⟨0, 0, by ext; simp⟩
  add_mem' := by
    rintro _ _ ⟨b, c, rfl⟩ ⟨d, e, rfl⟩
    exact ⟨b + d, c + e, by ext; simp [add_add_add_comm]⟩
  smul_mem' := by
    rintro a _ ⟨b, c, rfl⟩
    exact ⟨a • b, a • c, by ext; simp [mul_add]⟩

namespace PanelDesign

variable {G T : Type*} [Fintype G] [Fintype T] [DecidableEq G] [DecidableEq T]
variable (P : PanelDesign G T)

/-- The cell-size weighted cross product in Regression 1 (p. 6, footnote 5). -/
def weightedForm : LinearMap.BilinForm ℝ (G → T → ℝ) :=
  LinearMap.mk₂ ℝ (fun (X Y : G → T → ℝ) ↦ ∑ g, ∑ t, P.N g t * X g t * Y g t)
    (by intros; simp [mul_add, add_mul, Finset.sum_add_distrib])
    (by intros; simp [Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm])
    (by intros; simp [mul_add, Finset.sum_add_distrib])
    (by intros; simp [Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm])

/-- Assumption 1 (p. 5) makes the restricted cross product nondegenerate. -/
theorem weightedForm_nondegenerate (S : Submodule ℝ (G → T → ℝ)) :
    (P.weightedForm.restrict S).Nondegenerate := by
  have eq_zero (X : S) (hz : P.weightedForm X X = 0) : X = 0 := by
    apply Subtype.ext
    funext g t
    change X.val g t = 0
    by_contra h
    have hp := TWFEResidual.weighted_sq_pos X.val ⟨g, t, h⟩ P
    apply hp.ne'
    simpa only [weightedForm, LinearMap.mk₂_apply, mul_assoc, sq] using hz
  exact ⟨fun X h ↦ eq_zero X (h X), fun X h ↦ eq_zero X (h X)⟩

/-- Weighted projection of a cell array onto any linear space of fitted values. -/
theorem exists_weighted_projection (S : Submodule ℝ (G → T → ℝ)) (X : G → T → ℝ) :
    ∃ F ∈ S, ∀ Y ∈ S, P.weightedForm (X - F) Y = 0 := by
  let e := (P.weightedForm.restrict S).toDual (P.weightedForm_nondegenerate S)
  obtain ⟨F, hF⟩ := e.surjective ((P.weightedForm X).comp S.subtype)
  refine ⟨F, F.property, fun Y hY ↦ ?_⟩
  have he : P.weightedForm F Y = P.weightedForm X Y :=
    LinearMap.congr_fun hF (⟨Y, hY⟩ : S)
  rw [LinearMap.BilinForm.sub_left, he, sub_self]

/-- The residual on p. 7 exists for arbitrary positive sizes. Testing the projection on
group and period indicators gives equations (5) and (6) of Appendix A (p. 29). -/
theorem exists_residual : Nonempty (TWFEResidual P) := by
  obtain ⟨_, ⟨b, c, rfl⟩, h⟩ := P.exists_weighted_projection (fixedEffects G T) P.D
  refine ⟨⟨0, b, c, P.D - fun g t ↦ b g + c t, ?_, ?_, ?_⟩⟩
  · intro g t
    simp
  · intro g
    have hg := h (fun i _ ↦ if i = g then 1 else 0)
      ⟨fun i ↦ if i = g then 1 else 0, 0, by ext; simp⟩
    simp only [weightedForm, LinearMap.mk₂_apply] at hg
    simpa [← Finset.sum_mul] using hg
  · intro t
    have ht := h (fun _ j ↦ if j = t then 1 else 0)
      ⟨0, fun j ↦ if j = t then 1 else 0, by ext; simp⟩
    simp only [weightedForm, LinearMap.mk₂_apply] at ht
    simpa using ht

end PanelDesign

/-- Footnote 4 (p. 6). A nonzero residual is equivalent to treatment lying outside
the space of additive group and period effects. -/
theorem TWFEResidual.noncollinear_iff {G T : Type*} [Fintype G] [Fintype T]
    [DecidableEq G] [DecidableEq T]
    {P : PanelDesign G T} (R : TWFEResidual P) :
    R.Noncollinear ↔ P.D ∉ fixedEffects G T := by
  constructor
  · rintro h ⟨b, c, he⟩
    have hz := R.orthogonal 0 b c
    simp only [zero_add] at hz
    apply (R.cross_pos h).ne'
    rw [he]
    exact hz
  · intro h
    by_contra hn
    apply h
    refine ⟨fun g ↦ R.alpha + R.gamma g, R.lambda, ?_⟩
    funext g t
    have hz : R.eps g t = 0 := by
      by_contra he
      exact hn ⟨g, t, he⟩
    rw [R.decomp, hz, add_zero]

end CDH

/-!
## Proportional cell sizes and the TWFE residual

de Chaisemartin & D'Haultfœuille (2020), arXiv v7, Proposition 1 (p. 9) and its proof
(p. 29). Common growth across groups makes the joint cell shares factor into the two
marginal shares. Thus double demeaning solves both sets of normal equations.
-/

namespace CDH

namespace PanelDesign

variable {G T : Type*} [Fintype G] [Fintype T] [DecidableEq G] [DecidableEq T] {n : ℕ}

/-- The cell sizes are a product of strictly positive group and period factors. -/
def Separable (P : PanelDesign G T) : Prop :=
  ∃ (r : G → ℝ) (c : T → ℝ), (∀ g, 0 < r g) ∧ (∀ t, 0 < c t) ∧
    ∀ g t, P.N g t = r g * c t

/-- Proposition 1 (p. 9). At each step all groups have the same growth factor. -/
def CommonGrowth (P : PanelDesign G (Fin n)) : Prop :=
  ∀ g g' (t : Fin n) (h : t.val + 1 < n),
    P.N g ⟨t.val + 1, h⟩ / P.N g t = P.N g' ⟨t.val + 1, h⟩ / P.N g' t

/-- Proposition 1 (p. 9). The growth condition is exactly separability on a finite timeline.
For nonempty panels normalize the period factor to one in the first period. -/
theorem commonGrowth_iff_separable (P : PanelDesign G (Fin n)) :
    P.CommonGrowth ↔ P.Separable := by
  constructor
  · intro h
    cases isEmpty_or_nonempty G with
    | inl hg =>
      exact ⟨fun _ => 1, fun _ => 1, fun _ => one_pos, fun _ => one_pos,
        fun g => isEmptyElim g⟩
    | inr hg =>
      obtain ⟨g₀⟩ := hg
      cases n with
      | zero =>
        exact ⟨fun _ => 1, fun _ => 1, fun _ => one_pos, fun _ => one_pos,
          fun _ t => Fin.elim0 t⟩
      | succ n =>
        refine ⟨fun g => P.N g 0, fun t => P.N g₀ t / P.N g₀ 0, fun g => P.pos g 0,
          fun t => div_pos (P.pos g₀ t) (P.pos g₀ 0), ?_⟩
        intro g t
        induction t using Fin.induction with
        | zero => simp only [div_self (P.pos g₀ 0).ne', mul_one]
        | succ i ih =>
          have hstep := h g g₀ i.castSucc i.succ.isLt
          change P.N g i.succ / P.N g i.castSucc = P.N g₀ i.succ / P.N g₀ i.castSucc at hstep
          rw [(div_eq_iff (P.pos g i.castSucc).ne').mp hstep, ih]
          have := P.pos g₀ i.castSucc
          field_simp
  · rintro ⟨r, c, hr, _, hN⟩ g g' t ht
    simp only [hN, mul_div_mul_left _ _ (hr g).ne', mul_div_mul_left _ _ (hr g').ne']

variable (P : PanelDesign G T)

/-- The rank-one identity for cell sizes and their margins, including empty panels. -/
theorem size_mul_total (hs : P.Separable) (g : G) (t : T) :
    P.N g t * P.total = P.groupTotal g * P.periodTotal t := by
  obtain ⟨r, c, _, _, hN⟩ := hs
  simp only [total, groupTotal, periodTotal, hN, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- Averaging period means within a group yields the overall mean (Appendix A, p. 29). -/
theorem sum_periodMean (hs : P.Separable) (X : G → T → ℝ) (g : G) :
    ∑ t, P.N g t * P.periodMean X t = P.groupTotal g * P.grandMean X := by
  let : Nonempty G := ⟨g⟩
  cases isEmpty_or_nonempty T with
  | inl ht => simp [groupTotal]
  | inr ht =>
    calc
      _ = ∑ t, P.groupTotal g / P.total * ∑ i, P.N i t * X i t := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [(eq_div_iff P.total_pos.ne').mpr (P.size_mul_total hs g t), periodMean]
        have := P.periodTotal_pos t
        field_simp
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_comm, grandMean]
        ring

/-- Averaging group means within a period yields the overall mean (Appendix A, p. 29). -/
theorem sum_groupMean (hs : P.Separable) (X : G → T → ℝ) (t : T) :
    ∑ g, P.N g t * P.groupMean X g = P.periodTotal t * P.grandMean X := by
  let : Nonempty T := ⟨t⟩
  cases isEmpty_or_nonempty G with
  | inl hg => simp [periodTotal]
  | inr hg =>
    calc
      _ = ∑ g, P.periodTotal t / P.total * ∑ s, P.N g s * X g s := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [(eq_div_iff P.total_pos.ne').mpr (P.size_mul_total hs g t), groupMean]
        have := P.groupTotal_pos g
        field_simp
      _ = _ := by
        rw [← Finset.mul_sum, grandMean]
        ring

/-- Double demeaning of the treatment as in the example (p. 8) and Appendix A (p. 29). -/
def doubleDemeaned (g : G) (t : T) : ℝ :=
  P.D g t - P.groupMean P.D g - P.periodMean P.D t + P.grandMean P.D

/-- Appendix A, equation (5), p. 29, for the proposed closed form. -/
theorem doubleDemeaned_groupFOC (hs : P.Separable) (g : G) :
    ∑ t, P.N g t * P.doubleDemeaned g t = 0 := by
  cases isEmpty_or_nonempty T with
  | inl ht => simp
  | inr ht =>
    have h : P.groupTotal g * P.groupMean P.D g = ∑ t, P.N g t * P.D g t :=
      mul_div_cancel₀ _ (P.groupTotal_pos g).ne'
    simp only [doubleDemeaned, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, P.sum_periodMean hs, ← Finset.sum_mul]
    rw [← groupTotal, h]
    ring

/-- Appendix A, equation (6), p. 29, for the proposed closed form. -/
theorem doubleDemeaned_periodFOC (hs : P.Separable) (t : T) :
    ∑ g, P.N g t * P.doubleDemeaned g t = 0 := by
  cases isEmpty_or_nonempty G with
  | inl hg => simp
  | inr hg =>
    have h : P.periodTotal t * P.periodMean P.D t = ∑ g, P.N g t * P.D g t :=
      mul_div_cancel₀ _ (P.periodTotal_pos t).ne'
    simp only [doubleDemeaned, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, P.sum_groupMean hs, ← Finset.sum_mul]
    rw [← periodTotal, h]
    ring

/-- A TWFE fit under proportional sizes, with both normal equations proved (p. 29). -/
def separableResidual (hs : P.Separable) : TWFEResidual P where
  alpha := -P.grandMean P.D
  gamma := P.groupMean P.D
  lambda := P.periodMean P.D
  eps := P.doubleDemeaned
  decomp := by intro g t; unfold doubleDemeaned; ring
  groupFOC := P.doubleDemeaned_groupFOC hs
  periodFOC := P.doubleDemeaned_periodFOC hs

end PanelDesign

namespace TWFEResidual

variable {G T : Type*} [Fintype G] [Fintype T] [DecidableEq G] [DecidableEq T]
variable {P : PanelDesign G T}

/-- Proposition 1, Appendix A, p. 29. Every solution has this same residual. -/
theorem eps_eq_doubleDemeaned (R : TWFEResidual P) (hs : P.Separable) (g : G) (t : T) :
    R.eps g t = P.D g t - P.groupMean P.D g - P.periodMean P.D t + P.grandMean P.D := by
  rw [R.unique (P.separableResidual hs)]
  rfl

end TWFEResidual

namespace GrowthTypo

/-- The Appendix A, p. 29 typo tested on three periods. One group stays at size one
while the other doubles each period and adopts in the final period. -/
def design : PanelDesign (Fin 2) (Fin 3) where
  N := fun g t => if g = 0 then 1 else 2 ^ t.val
  D := fun g t => if g = 1 ∧ t = 2 then 1 else 0
  pos := by
    intro g t
    split
    · exact one_pos
    · exact pow_pos (by norm_num) _
  binary := by intro g t; split <;> simp

/-- Constancy of each group's growth over time does not suffice for double demeaning.
The group-zero normal equation would require a sum of zero, whereas the sum is 2/5. -/
theorem time_invariance_insufficient :
    (∀ g (t s : Fin 3) (ht : t.val + 1 < 3) (hs : s.val + 1 < 3),
      design.N g ⟨t.val + 1, ht⟩ / design.N g t =
      design.N g ⟨s.val + 1, hs⟩ / design.N g s) ∧
    (∑ t, design.N 0 t * design.doubleDemeaned 0 t) ≠ 0 := by
  constructor
  · intro g t s ht hs
    by_cases hg : g = 0
    · simp [design, hg]
    · simp [design, hg, pow_succ]
  · norm_num [PanelDesign.doubleDemeaned, PanelDesign.groupMean, PanelDesign.periodMean,
      PanelDesign.grandMean, PanelDesign.groupTotal, PanelDesign.periodTotal, PanelDesign.total,
      design, Fin.sum_univ_succ]

end GrowthTypo

end CDH

/-
Copyright (c) 2026 LeanEconometrics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanEconometrics contributors
-/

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

/-
Copyright (c) 2026 LeanEconometrics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanEconometrics contributors
-/

/-!
# Weights under common growth and staggered adoption

de Chaisemartin & D'Haultfœuille (2020), arXiv v7, Proposition 1 and Assumption 6,
pp. 9–10. Under proportional sizes, treated cells have smaller normalized residuals
when a larger share of the period or group is treated.
-/

namespace CDH

namespace PanelDesign

variable {G : Type*} [Fintype G] [DecidableEq G] {n : ℕ} (P : PanelDesign G (Fin n))

/-- Assumption 6 (p. 9), using adjacent periods and indexing from zero. -/
def Staggered : Prop :=
  ∀ g (t : Fin n) (h : t.val + 1 < n), P.D g t ≤ P.D g ⟨t.val + 1, h⟩

/-- Group `g` starts treatment at `s` and remains treated. -/
def AdoptsAt (g : G) (s : Fin n) : Prop := ∀ t, P.D g t = 1 ↔ s ≤ t

/-- Assumption 6 implies monotonicity for every pair of dates. -/
theorem staggered_monotone (ha : P.Staggered) (g : G) : Monotone (P.D g) := by
  cases n with
  | zero => intro t; exact Fin.elim0 t
  | succ n => exact Fin.monotone_iff_le_succ.mpr fun i => ha g i.castSucc i.succ.isLt

theorem treated_later (ha : P.Staggered) {g : G} {t u : Fin n} (ht : P.D g t = 1)
    (htu : t ≤ u) : P.D g u = 1 := by
  rcases P.binary g u with hu | hu
  · have h := P.staggered_monotone ha g htu
    rw [ht, hu] at h
    exact ((one_pos : (0 : ℝ) < 1).not_ge h).elim
  · exact hu

/-- The first treated date characterizes the whole path under Assumption 6. -/
theorem adoptsAt_of_first (ha : P.Staggered) {g : G} {s : Fin n} (hs : P.D g s = 1)
    (hfirst : ∀ t, t < s → P.D g t = 0) : P.AdoptsAt g s := by
  intro t
  refine ⟨fun ht => le_of_not_gt fun h => ?_, P.treated_later ha hs⟩
  exact zero_ne_one ((hfirst t h).symm.trans ht)

/-- Under common growth the same group shares enter every period mean, so staggered
adoption makes the treated fraction nondecreasing (p. 10). -/
theorem periodMean_monotone (hs : P.Separable) (ha : P.Staggered) :
    Monotone (P.periodMean P.D) := by
  obtain ⟨r, c, hr, hc, hN⟩ := hs
  have hm (t : Fin n) : P.periodMean P.D t = (∑ g, r g * P.D g t) / ∑ g, r g := by
    simp only [periodMean, periodTotal, fun g => (hN g t).trans (mul_comm _ _),
      mul_assoc, ← Finset.mul_sum]
    exact mul_div_mul_left _ _ (hc t).ne'
  intro t u htu
  rw [hm, hm]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun g _ =>
      mul_le_mul_of_nonneg_left (P.staggered_monotone ha g htu) (hr g).le)
    (Finset.sum_nonneg fun g _ => (hr g).le)

/-- With common period shares, earlier adoption increases the treated fraction of a
group, strictly so if the dates differ (p. 10). -/
theorem groupMean_adoption (hs : P.Separable) {g g' : G} {s s' : Fin n}
    (hg : P.AdoptsAt g s) (hg' : P.AdoptsAt g' s') (hle : s ≤ s') :
    P.groupMean P.D g' ≤ P.groupMean P.D g ∧
    (s < s' → P.groupMean P.D g' < P.groupMean P.D g) := by
  obtain ⟨r, c, hr, hc, hN⟩ := hs
  have hm (i : G) : P.groupMean P.D i = (∑ t, c t * P.D i t) / ∑ t, c t := by
    simp only [groupMean, groupTotal, hN, mul_assoc, ← Finset.mul_sum]
    exact mul_div_mul_left _ _ (hr i).ne'
  have hpoint (t : Fin n) (_ : t ∈ Finset.univ) : c t * P.D g' t ≤ c t * P.D g t := by
    apply mul_le_mul_of_nonneg_left _ (hc t).le
    rcases P.binary g' t with ht | ht
    · rw [ht]
      exact P.treatment_nonneg g t
    · rw [ht, (hg t).mpr (hle.trans ((hg' t).mp ht))]
  have hpos := Finset.sum_pos (fun t _ => hc t) (Finset.univ_nonempty_iff.mpr ⟨s⟩)
  rw [hm, hm]
  refine ⟨div_le_div_of_nonneg_right (Finset.sum_le_sum hpoint) hpos.le, fun hlt => ?_⟩
  apply div_lt_div_of_pos_right _ hpos
  refine Finset.sum_lt_sum hpoint ⟨s, Finset.mem_univ s, ?_⟩
  have hzero := (P.binary g' s).resolve_right (fun h => hlt.not_ge ((hg' s).mp h))
  rw [hzero, (hg s).mpr le_rfl, mul_zero, mul_one]
  exact hc s

end PanelDesign

namespace TWFEResidual

variable {G T : Type*} [Fintype G] [Fintype T] [DecidableEq G] [DecidableEq T]
variable {P : PanelDesign G T} (R : TWFEResidual P)

/-- Proposition 1, period comparison (p. 9), in both directions. -/
theorem w_lt_iff_periodMean_gt (h : R.Noncollinear) (hs : P.Separable)
    {g : G} {t u : T} (ht : P.D g t = 1) (hu : P.D g u = 1) :
    R.w g t < R.w g u ↔ P.periodMean P.D u < P.periodMean P.D t := by
  rw [w, w, div_lt_div_iff_of_pos_right (R.denom_pos h), R.eps_eq_doubleDemeaned hs,
    R.eps_eq_doubleDemeaned hs, ht, hu]
  constructor <;> intro hlt <;> linarith

/-- Proposition 1, group comparison (p. 9), in both directions. -/
theorem w_lt_iff_groupMean_gt (h : R.Noncollinear) (hs : P.Separable)
    {g g' : G} {t : T} (hg : P.D g t = 1) (hg' : P.D g' t = 1) :
    R.w g t < R.w g' t ↔ P.groupMean P.D g' < P.groupMean P.D g := by
  rw [w, w, div_lt_div_iff_of_pos_right (R.denom_pos h), R.eps_eq_doubleDemeaned hs,
    R.eps_eq_doubleDemeaned hs, hg, hg']
  constructor <;> intro hlt <;> linarith

end TWFEResidual

namespace TWFEResidual

variable {G : Type*} [Fintype G] [DecidableEq G] {n : ℕ}
variable {P : PanelDesign G (Fin n)} (R : TWFEResidual P)

/-- Proposition 1 (p. 9) with its original adjacent-period growth hypothesis. -/
theorem proposition_one (h : R.Noncollinear) (hc : P.CommonGrowth) :
    (∀ g t u, P.D g t = 1 → P.D g u = 1 →
      P.periodMean P.D u < P.periodMean P.D t → R.w g t < R.w g u) ∧
    (∀ g g' t, P.D g t = 1 → P.D g' t = 1 →
      P.groupMean P.D g' < P.groupMean P.D g → R.w g t < R.w g' t) := by
  have hs := P.commonGrowth_iff_separable.mp hc
  exact ⟨fun _ _ _ ht hu => (R.w_lt_iff_periodMean_gt h hs ht hu).mpr,
    fun _ _ _ hg hg' => (R.w_lt_iff_groupMean_gt h hs hg hg').mpr⟩

/-- After adoption the weights weakly decrease, with a strict decline whenever
the treated fraction increases (pp. 9–10). -/
theorem staggered_weights (h : R.Noncollinear) (hc : P.CommonGrowth) (ha : P.Staggered)
    {g : G} {t u : Fin n} (ht : P.D g t = 1) (htu : t ≤ u) :
    R.w g u ≤ R.w g t ∧ (P.periodMean P.D t < P.periodMean P.D u → R.w g u < R.w g t) := by
  have hs := P.commonGrowth_iff_separable.mp hc
  have hu := P.treated_later ha ht htu
  refine ⟨le_of_not_gt fun hlt => ?_, (R.w_lt_iff_periodMean_gt h hs hu ht).mpr⟩
  exact (P.periodMean_monotone hs ha htu).not_gt ((R.w_lt_iff_periodMean_gt h hs ht hu).mp hlt)

/-- In every common treated period, the earlier adopter has the smaller weight.
The comparison is strict for distinct dates (p. 10). -/
theorem earlier_adopter_weights (h : R.Noncollinear) (hc : P.CommonGrowth)
    {g g' : G} {s s' t : Fin n} (hg : P.AdoptsAt g s) (hg' : P.AdoptsAt g' s')
    (hle : s ≤ s') (ht : s' ≤ t) :
    R.w g t ≤ R.w g' t ∧ (s < s' → R.w g t < R.w g' t) := by
  have hs := P.commonGrowth_iff_separable.mp hc
  have hgt := (hg t).mpr (hle.trans ht)
  have hgt' := (hg' t).mpr ht
  obtain ⟨hweak, hstrict⟩ := P.groupMean_adoption hs hg hg' hle
  exact ⟨le_of_not_gt fun hlt => hweak.not_gt ((R.w_lt_iff_groupMean_gt h hs hgt' hgt).mp hlt),
    fun hlt => (R.w_lt_iff_groupMean_gt h hs hgt hgt').mpr (hstrict hlt)⟩

end TWFEResidual

end CDH

/-
Copyright (c) 2026 LeanEconometrics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanEconometrics contributors
-/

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

set_option linter.style.longLine false
#print axioms CDH.PanelDesign
#print axioms CDH.PanelDesign.mk
#print axioms CDH.PanelDesign.N
#print axioms CDH.PanelDesign.D
#print axioms CDH.PanelDesign.pos
#print axioms CDH.PanelDesign.binary
#print axioms CDH.PanelDesign.treatment_nonneg
#print axioms CDH.PanelDesign.groupTotal
#print axioms CDH.PanelDesign.periodTotal
#print axioms CDH.PanelDesign.total
#print axioms CDH.PanelDesign.treatedTotal
#print axioms CDH.PanelDesign.groupMean
#print axioms CDH.PanelDesign.periodMean
#print axioms CDH.PanelDesign.grandMean
#print axioms CDH.PanelDesign.groupTotal_pos
#print axioms CDH.PanelDesign.periodTotal_pos
#print axioms CDH.PanelDesign.total_pos
#print axioms CDH.PanelDesign.treatedTotal_nonneg
#print axioms CDH.PanelDesign.treatedTotal_pos
#print axioms CDH.PanelDesign.share
#print axioms CDH.PanelDesign.mass
#print axioms CDH.PanelDesign.mass_nonneg
#print axioms CDH.PanelDesign.mass_pos
#print axioms CDH.PanelDesign.sum_mass
#print axioms CDH.PanelDesign.sum_treated
#print axioms CDH.TWFEResidual
#print axioms CDH.TWFEResidual.mk
#print axioms CDH.TWFEResidual.alpha
#print axioms CDH.TWFEResidual.gamma
#print axioms CDH.TWFEResidual.lambda
#print axioms CDH.TWFEResidual.eps
#print axioms CDH.TWFEResidual.decomp
#print axioms CDH.TWFEResidual.groupFOC
#print axioms CDH.TWFEResidual.periodFOC
#print axioms CDH.TWFEResidual.orthogonal
#print axioms CDH.TWFEResidual.frisch_waugh
#print axioms CDH.TWFEResidual.orthogonal_difference
#print axioms CDH.TWFEResidual.weighted_sq_pos
#print axioms CDH.TWFEResidual.unique
#print axioms CDH.TWFEResidual.Noncollinear
#print axioms CDH.TWFEResidual.cross_pos
#print axioms CDH.TWFEResidual.exists_treated
#print axioms CDH.TWFEResidual.treatedTotal_pos
#print axioms CDH.TWFEResidual.denom
#print axioms CDH.TWFEResidual.denom_eq_treated
#print axioms CDH.TWFEResidual.denom_eq_cross
#print axioms CDH.TWFEResidual.denom_eq_sq
#print axioms CDH.TWFEResidual.denom_pos
#print axioms CDH.TWFEResidual.w
#print axioms CDH.TWFEResidual.W
#print axioms CDH.TWFEResidual.W_div_share
#print axioms CDH.TWFEResidual.sum_W
#print axioms CDH.TWFEResidual.sum_mass_w
#print axioms CDH.TWFEResidual.sum_treated_W
#print axioms CDH.fixedEffects
#print axioms CDH.PanelDesign.weightedForm
#print axioms CDH.PanelDesign.weightedForm_nondegenerate
#print axioms CDH.PanelDesign.exists_weighted_projection
#print axioms CDH.PanelDesign.exists_residual
#print axioms CDH.TWFEResidual.noncollinear_iff
#print axioms CDH.PanelDesign.Separable
#print axioms CDH.PanelDesign.CommonGrowth
#print axioms CDH.PanelDesign.commonGrowth_iff_separable
#print axioms CDH.PanelDesign.size_mul_total
#print axioms CDH.PanelDesign.sum_periodMean
#print axioms CDH.PanelDesign.sum_groupMean
#print axioms CDH.PanelDesign.doubleDemeaned
#print axioms CDH.PanelDesign.doubleDemeaned_groupFOC
#print axioms CDH.PanelDesign.doubleDemeaned_periodFOC
#print axioms CDH.PanelDesign.separableResidual
#print axioms CDH.TWFEResidual.eps_eq_doubleDemeaned
#print axioms CDH.GrowthTypo.design
#print axioms CDH.GrowthTypo.time_invariance_insufficient
#print axioms CDH.ConditionalOutcomes
#print axioms CDH.ConditionalOutcomes.mk
#print axioms CDH.ConditionalOutcomes.Y0_cond
#print axioms CDH.ConditionalOutcomes.Delta_cond
#print axioms CDH.ConditionalOutcomes.Y_cond
#print axioms CDH.ConditionalOutcomes.observed
#print axioms CDH.ConditionalOutcomes.common
#print axioms CDH.ConditionalOutcomes.ofMeans
#print axioms CDH.ConditionalOutcomes.changes_of_adjacent
#print axioms CDH.ConditionalOutcomes.ofAdjacentMeans
#print axioms CDH.ConditionalOutcomes.ofEffects
#print axioms CDH.ConditionalOutcomes.withEffects
#print axioms CDH.ConditionalOutcomes.lemma_one
#print axioms CDH.PanelDesign.att
#print axioms CDH.PanelDesign.att_eq_treated
#print axioms CDH.TWFEResidual.coefficient
#print axioms CDH.TWFEResidual.loading
#print axioms CDH.TWFEResidual.coefficient_eq_sum
#print axioms CDH.TWFEResidual.beta
#print axioms CDH.TWFEResidual.untreated_zero
#print axioms CDH.TWFEResidual.mass_mul_w
#print axioms CDH.TWFEResidual.decomposition
#print axioms CDH.TWFEResidual.theorem_one_conditional
#print axioms CDH.TWFEResidual.homogeneous
#print axioms CDH.TWFEResidual.bias
#print axioms CDH.TWFEResidual.unit_weights
#print axioms CDH.PanelDesign.sigmaDelta
#print axioms CDH.TWFEResidual.sigmaW
#print axioms CDH.TWFEResidual.sigmaW_sq
#print axioms CDH.TWFEResidual.sigmaW_eq_zero_iff
#print axioms CDH.TWFEResidual.abs_bias_le
#print axioms CDH.TWFEResidual.beta_eq_att_of_sigmaW_zero
#print axioms CDH.TWFEResidual.abs_beta_le
#print axioms CDH.TWFEResidual.sigmaDelta_lower_bound
#print axioms CDH.TWFEResidual.sharpEffects
#print axioms CDH.TWFEResidual.sharpEffects_att
#print axioms CDH.TWFEResidual.sharp_attainment
#print axioms CDH.TWFEResidual.corollary_one
#print axioms CDH.condExp_sum_eq
#print axioms CDH.condExp_panel
#print axioms CDH.integral_eq_of_condExp_eq
#print axioms CDH.theorem_one_unconditional
#print axioms CDH.theorem_one_from_outcomes
#print axioms CDH.PanelDesign.Staggered
#print axioms CDH.PanelDesign.AdoptsAt
#print axioms CDH.PanelDesign.staggered_monotone
#print axioms CDH.PanelDesign.treated_later
#print axioms CDH.PanelDesign.adoptsAt_of_first
#print axioms CDH.PanelDesign.periodMean_monotone
#print axioms CDH.PanelDesign.groupMean_adoption
#print axioms CDH.TWFEResidual.w_lt_iff_periodMean_gt
#print axioms CDH.TWFEResidual.w_lt_iff_groupMean_gt
#print axioms CDH.TWFEResidual.proposition_one
#print axioms CDH.TWFEResidual.staggered_weights
#print axioms CDH.TWFEResidual.earlier_adopter_weights
#print axioms CDH.Example.panel
#print axioms CDH.Example.staggered
#print axioms CDH.Example.separable
#print axioms CDH.Example.fit
#print axioms CDH.Example.residuals
#print axioms CDH.Example.noncollinear
#print axioms CDH.Example.treated_total
#print axioms CDH.Example.denominator
#print axioms CDH.Example.weights
#print axioms CDH.Example.effective_weights
#print axioms CDH.Example.negative_weights
#print axioms CDH.Example.decomposition
#print axioms CDH.Example.did₁
#print axioms CDH.Example.did₂
#print axioms CDH.Example.did₁_eq
#print axioms CDH.Example.did₂_eq
#print axioms CDH.Example.did_decomposition
#print axioms CDH.Example.reversal
#print axioms CDH.Example.positive_effects
#print axioms CDH.Example.sign_reversal
#print axioms CDH.Example.sign_reversal_unconditional
#print axioms CDH.Example.homogeneous
#print axioms CDH.Example.unequal
#print axioms CDH.Example.unequal_residual
