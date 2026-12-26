import Lebl.GuideToCultivatingComplexAnalysis.AppendixA.Euclidean
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Tactic.Linarith

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.AppendixA
open Metric InnerProductGeometry
open scoped Real

/-- Lebl's unit sphere in real three-dimensional space. -/
abbrev UnitSphere := ↥(sphere (0 : RealCoordinates 3) 1)

private lemma radiusOne (x : UnitSphere) : ‖x.val‖ = 1 :=
  mem_sphere_zero_iff_norm.mp x.property

private lemma unitCosine (x y : UnitSphere) :
    Real.cos (angle x.val y.val) = inner ℝ x.val y.val := by
  rw [cos_angle, radiusOne, radiusOne, one_mul, div_one]

/-- Subtract the component parallel to the middle radius y. -/
private def transverse (x y : UnitSphere) :=
  x.val - Real.cos (angle x.val y.val) • y.val

private lemma transverseLength (x y : UnitSphere) :
    ‖transverse x y‖ = Real.sin (angle x.val y.val) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (sin_angle_nonneg _ _)).mp
  rw [← real_inner_self_eq_norm_sq]
  unfold transverse
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, radiusOne, radiusOne,
    real_inner_comm y.val x.val, ← unitCosine, angle_comm y.val x.val]
  linarith [Real.sin_sq_add_cos_sq (angle x.val y.val)]

/-- Supplied proof of the triangle inequality omitted on p. 234.
The transverse inner product is at least minus the product of the
two transverse lengths. This is exactly the cosine addition estimate
when the sum of the two angles is at most π. -/
private lemma greatCircleTriangle (x y z : UnitSphere) :
    angle x.val z.val ≤ angle x.val y.val + angle y.val z.val := by
  rcases le_total π (angle x.val y.val + angle y.val z.val) with large | small
  · exact (angle_le_pi _ _).trans large
  apply (Real.strictAntiOn_cos.le_iff_ge
    ⟨add_nonneg (angle_nonneg _ _) (angle_nonneg _ _), small⟩
    ⟨angle_nonneg _ _, angle_le_pi _ _⟩).mp
  have lower := neg_le_of_abs_le (abs_real_inner_le_norm (transverse x y) (transverse z y))
  rw [transverseLength, transverseLength] at lower
  unfold transverse at lower
  rw [inner_sub_left, inner_sub_right, real_inner_smul_right,
    real_inner_smul_left, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, radiusOne, angle_comm z.val y.val,
    ← unitCosine, ← unitCosine, ← unitCosine] at lower
  rw [Real.cos_add]
  linarith

/-- Example A.1.7. Angular distance measures the angle between unit
radii, so antipodal points have distance π. -/
theorem example_A_1_7 :
    MetricConditions (fun x y : UnitSphere => angle x.val y.val) ∧
    ∀ x y : UnitSphere, (∑ i, x.val i ^ 2) = 1 ∧
      angle x.val y.val = Real.arccos (∑ i, x.val i * y.val i) := by
  refine ⟨⟨fun _ _ => angle_nonneg _ _, ?_, fun _ _ => angle_comm _ _, greatCircleTriangle⟩, ?_⟩
  · intro x y
    constructor
    · intro zero
      exact Subtype.ext (eq_of_angle_eq_zero_of_norm_eq zero
        ((radiusOne x).trans (radiusOne y).symm))
    · rintro rfl
      exact angle_self (norm_ne_zero_iff.mp ((radiusOne x).trans_ne one_ne_zero))
  · intro x y
    constructor
    · have squared := EuclideanSpace.norm_sq_eq x.val
      simpa only [radiusOne, one_pow, Real.norm_eq_abs, sq_abs] using squared.symm
    · rw [angle, radiusOne, radiusOne, one_mul, div_one, PiLp.inner_apply]
      simp only [Real.inner_apply]
abbrev SphericalAngleDistance := @example_A_1_7 -- 234:84-105

end Lebl.GuideToCultivatingComplexAnalysis.AppendixA
