import Bruckner.ElementaryRealAnalysis.Chapter11.Coordinates
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! §11.10. The area is two-dimensional Hausdorff measure in three-space,
not ambient volume. Degenerate pairs give zero area and zero cross product. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter11

open InnerProductGeometry Matrix MeasureTheory Measure WithLp
open scoped RealInnerProductSpace

abbrev p706_l07 (x y : Rn 3) : Rn 3 := toLp 2 (ofLp x ⨯₃ ofLp y)

abbrev VectorProduct := p706_l07

theorem p706_l08 (x y : Rn 3) :
    VectorProduct x y =
      !₂[x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0] := rfl

abbrev ThreeCoordinatesOfTheCrossProduct := p706_l08

theorem exercise_11_10_8 (x y : Rn 3) :
    ⟪VectorProduct x y, x⟫_ℝ = 0 ∧ ⟪VectorProduct x y, y⟫_ℝ = 0 := by
  simp only [VectorProduct, p706_l07, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, ofLp_toLp, dot_self_cross, dot_cross_self, and_self]

abbrev CrossProductIsNormalToBothFactors := exercise_11_10_8

theorem p706_l10 (x y : Rn 3) {z : Rn 3} (hz : z ∈ Submodule.span ℝ ({x, y} : Set (Rn 3))) :
    ⟪VectorProduct x y, z⟫_ℝ = 0 := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hz
  obtain ⟨hx, hy⟩ := exercise_11_10_8 x y
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hx, hy, mul_zero, mul_zero,
    add_zero]

abbrev CrossProductIsNormalToTheSpan := p706_l10

theorem p706_l12 (x y : Rn 3) :
    0 ≤ angle x y ∧ angle x y ≤ Real.pi ∧
    ‖VectorProduct x y‖ = ‖x‖ * ‖y‖ * Real.sin (angle x y) :=
  ⟨angle_nonneg x y, angle_le_pi x y, norm_ofLp_crossProduct x y⟩

abbrev CrossProductNormByIncludedAngle := p706_l12

theorem p706_l14 (x y : Rn 3) :
    μHE[2] (parallelepiped ![x, y]) = ENNReal.ofReal ‖VectorProduct x y‖ := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let L : Rn 2 →ₗ[ℝ] Rn 3 := b.toBasis.constr ℝ ![x, y]
  have hb : (fun i => L (b i)) = ![x, y] := funext fun i => b.toBasis.constr_basis ℝ _ i
  have hd : L.normDet = ‖VectorProduct x y‖ := by
    rw [(p706_l12 x y).2.2, mul_comm (‖x‖ * ‖y‖), sin_angle_mul_norm_mul_norm]
    have hg := L.normDet_sq_eq_det_gram b
    rw [hb, Matrix.det_fin_two] at hg
    have hg' : L.normDet ^ 2 = ⟪x, x⟫_ℝ * ⟪y, y⟫_ℝ - ⟪x, y⟫_ℝ * ⟪x, y⟫_ℝ := by
      simpa [Matrix.gram_apply, real_inner_comm x y] using hg
    rw [← hg', Real.sqrt_sq L.normDet_nonneg]
  have h := L.euclideanHausdorffMeasure_image_eq_normDet_mul_volume (parallelepiped b)
  rw [b.volume_parallelepiped, mul_one, hd, image_parallelepiped, Function.comp_def, hb] at h
  simpa only [Rn, p666_l15, finrank_euclideanSpace_fin] using h

abbrev CrossProductMagnitudeIsParallelogramArea := p706_l14

end Bruckner.ElementaryRealAnalysis.Chapter11
