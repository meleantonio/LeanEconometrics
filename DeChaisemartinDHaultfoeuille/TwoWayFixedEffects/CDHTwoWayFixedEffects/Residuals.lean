/-
Copyright (c) 2026 LeanEconometrics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanEconometrics contributors
-/
import CDHTwoWayFixedEffects.Panel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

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
