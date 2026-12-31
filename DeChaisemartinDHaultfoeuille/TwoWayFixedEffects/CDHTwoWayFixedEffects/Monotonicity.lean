/-
Copyright (c) 2026 LeanEconometrics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanEconometrics contributors
-/
import CDHTwoWayFixedEffects.Residuals
import Mathlib.Order.Fin.Basic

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
