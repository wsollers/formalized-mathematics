import Mathlib.Data.Real.Basic

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.AppendixA

/-- Lebl's four conditions on a proposed distance, pp. 231–232.
No metric on X is assumed in advance. -/
def definition_A_1_1 {X : Type*} (d : X → X → ℝ) : Prop :=
  (∀ x y, 0 ≤ d x y) ∧
  (∀ x y, d x y = 0 ↔ x = y) ∧
  (∀ x y, d x y = d y x) ∧
  (∀ x y z, d x z ≤ d x y + d y z)
abbrev MetricConditions := @definition_A_1_1 -- 231:13-232:11

/-- Example A.1.2. Split the displacement from x to z at y and
apply the real triangle inequality to the two displacements. -/
theorem example_A_1_2 : MetricConditions (fun x y : ℝ => |x - y|) := by
  refine ⟨fun _ _ => abs_nonneg _, fun _ _ => abs_eq_zero.trans sub_eq_zero,
    fun x y => abs_sub_comm x y, ?_⟩
  intro x y z
  calc
    |x - z| = |(x - y) + (y - z)| := by rw [sub_add_sub_cancel]
    _ ≤ |x - y| + |y - z| := abs_add_le _ _
abbrev RealLineMetric := @example_A_1_2 -- 232:18-26

end Lebl.GuideToCultivatingComplexAnalysis.AppendixA
