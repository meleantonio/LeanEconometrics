/-
Copyright (c) 2026 LeanEconometrics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanEconometrics contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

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
