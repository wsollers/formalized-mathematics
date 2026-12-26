import Lebl.GuideToCultivatingComplexAnalysis.AppendixA.MetricAxioms

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.AppendixA
open Set

/-- Definition A.1.10 requires a center in the ambient space, even
for the empty subset. The bound can be any real number. -/
def definition_A_1_10 {X : Type*} [MetricSpace X] (S : Set X) : Prop :=
  ∃ p : X, ∃ B : ℝ, ∀ x ∈ S, dist p x ≤ B
abbrev BoundedAboutSomePoint := @definition_A_1_10 -- 235:9-13

open Classical in
/-- The discrete distance on an arbitrary set, p. 235. -/
def p235_l15 {X : Type*} (x y : X) : ℝ := if x = y then 0 else 1
abbrev UnitOffDiagonal := @p235_l15 -- 235:15-16

/-- The ordinary real line has points farther from a proposed center
than any proposed bound. In the discrete metric, zero serves as a
center and one is a bound. -/
theorem p235_l14 : ¬BoundedAboutSomePoint (univ : Set ℝ) ∧
    ∃ c : ℝ, ∀ x : ℝ, UnitOffDiagonal c x ≤ 1 := by
  constructor
  · rintro ⟨center, B, bound⟩
    have far := bound (center - (B + 1)) (mem_univ _)
    rw [Real.dist_eq, sub_sub_cancel] at far
    exact (lt_add_one B).not_ge ((le_abs_self _).trans far)
  · refine ⟨0, fun x => ?_⟩
    unfold UnitOffDiagonal p235_l15
    split
    · exact zero_le_one
    · exact le_rfl
abbrev TwoMetricsOnTheLine := @p235_l14 -- 235:14-16

end Lebl.GuideToCultivatingComplexAnalysis.AppendixA
