import Mathlib.Data.Real.Basic
import Mathlib.Topology.MetricSpace.Basic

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

/-- The subspace metric of Definition A.1.9 is the ambient distance
pulled back by the inclusion of the subset. -/
abbrev definition_A_1_9 {X : Type*} [m : MetricSpace X] (S : Set X) : MetricSpace S :=
  MetricSpace.induced Subtype.val Subtype.val_injective m
abbrev InducedMetric := @definition_A_1_9 -- 235:5-8

/-- Proposition A.1.8. Restrict the four metric conditions to the subset.
For separation use that equality of underlying points gives equality in S. -/
theorem proposition_A_1_8 {X : Type*} [MetricSpace X] (S : Set X) :
    MetricConditions (fun x y : S => dist x.val y.val) := by
  letI : MetricSpace S := definition_A_1_9 S
  change MetricConditions (fun x y : S => dist x y)
  refine ⟨fun x y => dist_nonneg (x := x.val) (y := y.val), ?_,
    fun x y => dist_comm x.val y.val, fun x y z => dist_triangle x.val y.val z.val⟩
  intro x y
  exact (dist_eq_zero (x := x.val) (y := y.val)).trans Subtype.val_injective.eq_iff
abbrev RestrictedDistance := @proposition_A_1_8 -- 235:3-4

open scoped NNReal in
/-- Supplied solution of Exercise A.1.2. Apply the increasing
function to the original triangle inequality, then use subadditivity
to separate the two legs. -/
theorem exercise_A_1_2 {X : Type*} [MetricSpace X] {φ : ℝ≥0 → ℝ}
    (increasing : Monotone φ) (nonnegative : ∀ t, 0 ≤ φ t)
    (zero : ∀ t, φ t = 0 ↔ t = 0) (subadditive : ∀ s t, φ (s + t) ≤ φ s + φ t) :
    MetricConditions (fun x y : X => φ (nndist x y)) := by
  constructor
  · intro x y
    exact nonnegative (nndist x y)
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    exact (zero (nndist x y)).trans nndist_eq_zero
  · intro x y
    exact congrArg φ (nndist_comm x y)
  · intro x y z
    calc
      φ (nndist x z) ≤ φ (nndist x y + nndist y z) := increasing (nndist_triangle x y z)
      _ ≤ φ (nndist x y) + φ (nndist y z) := subadditive _ _
abbrev TransformDistance := @exercise_A_1_2 -- 235:25-29

end Lebl.GuideToCultivatingComplexAnalysis.AppendixA
