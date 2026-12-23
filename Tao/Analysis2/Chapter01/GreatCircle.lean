import Tao.Analysis2.Chapter01.SphericalCurves

/-! Example 1.1.12 continued. Construct a shortest arc of a great circle,
including coincident and antipodal endpoints. -/

namespace Tao.Analysis2.Chapter01

noncomputable section

open InnerProductGeometry Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal

def greatCircle (x u : AmbientSpace) (t : ℝ) := cos t • x + sin t • u

lemma greatCircleDirection {x y : AmbientSpace} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ u : AmbientSpace, ‖u‖ = 1 ∧ ⟪x, u⟫ = 0 ∧ greatCircle x u (angle x y) = y := by
  let v := y - cos (angle x y) • x
  have hv : ⟪x, v⟫ = 0 := by
    unfold v
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx,
      inner_eq_cos_angle_of_norm_eq_one hx hy]
    ring
  have hvn : ‖v‖ = sin (angle x y) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (sin_angle_nonneg ..)).mp
    unfold v
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hx, hy, mul_one, sq_abs,
      real_inner_smul_right, real_inner_comm x y, inner_eq_cos_angle_of_norm_eq_one hx hy,
      Real.sin_sq]
    ring
  by_cases h : v = 0
  · letI : Fact (Module.finrank ℝ AmbientSpace = 2 + 1) := ⟨by simp [AmbientSpace]⟩
    let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2 (unitVectorNeZero hx)
    refine ⟨(b 0).val, b.norm_eq_one 0,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b 0).property, ?_⟩
    rw [greatCircle, ← hvn, h, norm_zero, zero_smul, add_zero]
    exact (sub_eq_zero.mp h).symm
  · refine ⟨‖v‖⁻¹ • v, ?_, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
    · rw [real_inner_smul_right, hv, mul_zero]
    · rw [greatCircle, ← hvn, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]
      unfold v
      abel

lemma greatCircleInner {x u : AmbientSpace} (hx : ‖x‖ = 1) (hu : ‖u‖ = 1)
    (hxu : ⟪x, u⟫ = 0) (s t : ℝ) :
    ⟪greatCircle x u s, greatCircle x u t⟫ = cos (s - t) := by
  unfold greatCircle
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm x u, hx, hu, hxu, cos_sub]
  ring

lemma greatCircleNorm {x u : AmbientSpace} (hx : ‖x‖ = 1) (hu : ‖u‖ = 1)
    (hxu : ⟪x, u⟫ = 0) (t : ℝ) : ‖greatCircle x u t‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq, greatCircleInner hx hu hxu, sub_self, cos_zero, one_pow]

lemma greatCircleLipschitz {x u : AmbientSpace} (hx : ‖x‖ = 1) (hu : ‖u‖ = 1)
    (hxu : ⟪x, u⟫ = 0) : LipschitzWith 1 (greatCircle x u) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  apply (sq_le_sq₀ dist_nonneg (abs_nonneg _)).mp
  rw [sq_abs, dist_eq_norm, norm_sub_sq_real, greatCircleNorm hx hu hxu,
    greatCircleNorm hx hu hxu, greatCircleInner hx hu hxu]
  have h := Real.sin_sq_le_sq (x := (s - t) / 2)
  rw [sin_sq_eq_half_sub, two_mul, add_halves] at h
  linarith

/-- A curve's length is the supremum of its inscribed polygonal lengths
in ambient three-dimensional Euclidean space. -/
def curveLengths (x y : UnitSphere) : Set ℝ≥0∞ :=
  {L | ∃ (T : ℝ) (f : ℝ → AmbientSpace), 0 ≤ T ∧ ContinuousOn f (Icc 0 T) ∧
    (∀ t ∈ Icc 0 T, ‖f t‖ = 1) ∧ f 0 = x.val ∧ f T = y.val ∧ eVariationOn f (Icc 0 T) = L}

theorem example_1_1_12 (x y : UnitSphere) :
    MetricLaws arcDistance ∧ IsLeast (curveLengths x y) (ENNReal.ofReal (arcDistance x y)) ∧
    ∃ u : AmbientSpace, ‖u‖ = 1 ∧ ⟪x.val, u⟫ = 0 ∧
      greatCircle x.val u 0 = x.val ∧ greatCircle x.val u (arcDistance x y) = y.val ∧
      (∀ t, ‖greatCircle x.val u t‖ = 1) ∧
      eVariationOn (greatCircle x.val u) (Icc 0 (arcDistance x y)) =
        ENNReal.ofReal (arcDistance x y) := by
  have hl : ENNReal.ofReal (arcDistance x y) ∈ lowerBounds (curveLengths x y) := by
    rintro L ⟨T, f, hT, hf, hu, h0, hend, rfl⟩
    have h := angle_le_curveLength hT hf hu
    rw [h0, hend] at h
    exact h
  obtain ⟨u, hu, hxu, hend⟩ := greatCircleDirection x.property y.property
  have h0 : greatCircle x.val u 0 = x.val := by simp [greatCircle]
  have hn := greatCircleNorm x.property hu hxu
  have hLip := greatCircleLipschitz x.property hu hxu
  let T := arcDistance x y
  have hT : 0 ≤ T := p019_l27.nonneg x y
  have hmem : eVariationOn (greatCircle x.val u) (Icc 0 T) ∈ curveLengths x y :=
    ⟨T, greatCircle x.val u, hT, hLip.continuous.continuousOn, fun t _ => hn t, h0, hend, rfl⟩
  have heq : eVariationOn (greatCircle x.val u) (Icc 0 T) = ENNReal.ofReal T := by
    refine le_antisymm ?_ (hl hmem)
    have hbound := hLip.lipschitzOnWith.comp_eVariationOn_le (mapsTo_id (Icc 0 T))
    have hi := (@monotoneOn_id ℝ _ (Icc 0 T)).eVariationOn_le
      (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT)
    simp only [inter_self, id_eq, sub_zero] at hi
    simp only [Function.comp_id, ENNReal.coe_one, one_mul] at hbound
    exact hbound.trans hi
  exact ⟨p019_l27, ⟨heq ▸ hmem, hl⟩, u, hu, hxu, h0, hend, hn, heq⟩

abbrev ShortestSphericalArc := example_1_1_12

end
end Tao.Analysis2.Chapter01
