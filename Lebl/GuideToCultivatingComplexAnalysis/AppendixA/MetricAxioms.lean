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

/-- Supplied solution of Exercise A.1.3(a). Nonnegativity forces
both summands to vanish if their sum does. For the triangle law,
add the factor inequalities and regroup by the two legs. -/
theorem exercise_A_1_3_a (X Y : Type*) [MetricSpace X] [MetricSpace Y] :
    MetricConditions (fun p q : X × Y => dist p.1 q.1 + dist p.2 q.2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p q
    exact add_nonneg dist_nonneg dist_nonneg
  · intro p q
    rw [add_eq_zero_iff_of_nonneg dist_nonneg dist_nonneg, dist_eq_zero, dist_eq_zero,
      Prod.ext_iff]
  · intro p q
    exact congrArg₂ (· + ·) (dist_comm p.1 q.1) (dist_comm p.2 q.2)
  · intro p q r
    calc
      dist p.1 r.1 + dist p.2 r.2
          ≤ (dist p.1 q.1 + dist q.1 r.1) + (dist p.2 q.2 + dist q.2 r.2) :=
        add_le_add (dist_triangle _ _ _) (dist_triangle _ _ _)
      _ = (dist p.1 q.1 + dist p.2 q.2) + (dist q.1 r.1 + dist q.2 r.2) :=
        add_add_add_comm _ _ _ _
abbrev AddFactorDistances := @exercise_A_1_3_a -- 235:30-34

/-- Supplied solution of Exercise A.1.3(b). Each factor distance
is bounded by the maximum. The two triangle inequalities therefore
give the same upper bound for both distances between the endpoints. -/
theorem exercise_A_1_3_b (X Y : Type*) [MetricSpace X] [MetricSpace Y] :
    MetricConditions (fun p q : X × Y => max (dist p.1 q.1) (dist p.2 q.2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p q
    exact dist_nonneg.trans (le_max_left _ _)
  · intro p q
    constructor
    · intro vanishes
      obtain ⟨first, second⟩ := max_le_iff.mp vanishes.le
      exact Prod.ext (dist_eq_zero.mp (first.antisymm dist_nonneg))
        (dist_eq_zero.mp (second.antisymm dist_nonneg))
    · rintro rfl
      simp
  · intro p q
    exact congrArg₂ max (dist_comm p.1 q.1) (dist_comm p.2 q.2)
  · intro p q r
    apply max_le
    · exact (dist_triangle p.1 q.1 r.1).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
    · exact (dist_triangle p.2 q.2 r.2).trans (add_le_add (le_max_right _ _) (le_max_right _ _))
abbrev MaxFactorDistances := @exercise_A_1_3_b -- 235:35-38

end Lebl.GuideToCultivatingComplexAnalysis.AppendixA
