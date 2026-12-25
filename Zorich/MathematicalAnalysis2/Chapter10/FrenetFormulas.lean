import Zorich.MathematicalAnalysis2.Chapter10.CurveCurvature
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

open scoped ContDiff RealInnerProductSpace Matrix
open Filter Topology

-- PDF 90:17–20. Take the cross product in the oriented orthonormal frame.
def curveBinormal (r : ℝ → EuclideanThreeSpace) (s : ℝ) : EuclideanThreeSpace :=
  WithLp.toLp 2 (crossProduct (deriv r s).ofLp (principalNormal r s).ofLp)

def curveTorsion (r : ℝ → EuclideanThreeSpace) (s : ℝ) : ℝ :=
  ⟪curveBinormal r s, deriv (principalNormal r) s⟫

variable {I : Set ℝ} {r : ℝ → EuclideanThreeSpace} {s : ℝ}

theorem frenetFrameOrthonormal (domain : IsOpen I) (smooth : ContDiffOn ℝ ∞ r I)
    (natural : arcLengthParametrization r I) (inside : s ∈ I) (positive : 0 < curveCurvature r s) :
    Orthonormal ℝ ![deriv r s, principalNormal r s, curveBinormal r s] := by
  have tangent := exercise_10_3_6_a domain smooth natural inside
  obtain ⟨_, perpendicular, criterion, _⟩ := exercise_10_3_6_b domain smooth natural inside
  have normal := criterion.mpr positive
  let u := deriv r s
  let v := principalNormal r s
  let w := curveBinormal r s
  have uu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, tangent, one_pow]
  have vv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, normal, one_pow]
  have uv : ⟪u, v⟫ = 0 := perpendicular
  have vu : ⟪v, u⟫ = 0 := (real_inner_comm u v).trans uv
  have wu : ⟪w, u⟫ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    exact dot_self_cross _ _
  have wv : ⟪w, v⟫ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    exact dot_cross_self _ _
  have ww : ⟪w, w⟫ = 1 := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at uu vv uv vu ⊢
    change crossProduct u.ofLp v.ofLp ⬝ᵥ crossProduct u.ofLp v.ofLp = 1
    rw [cross_dot_cross, uu, vv, uv, vu, one_mul, zero_mul, sub_zero]
  have uw := (real_inner_comm w u).trans wu
  have vw := (real_inner_comm w v).trans wv
  rw [orthonormal_iff_ite]
  intro i j
  change ⟪![u, v, w] i, ![u, v, w] j⟫ = _
  fin_cases i <;> fin_cases j
  · exact uu
  · exact uv
  · exact uw
  · exact vu
  · exact vv
  · exact vw
  · exact wu
  · exact wv
  · exact ww

private theorem expandInFrame {u v w : EuclideanThreeSpace}
    (frame : Orthonormal ℝ ![u, v, w]) (x : EuclideanThreeSpace) :
    x = ⟪u, x⟫ • u + ⟪v, x⟫ • v + ⟪w, x⟫ • w := by
  have spans := frame.linearIndependent.span_eq_top_of_card_eq_finrank
    (by simp [EuclideanThreeSpace])
  have expansion := (OrthonormalBasis.mk frame spans.ge).sum_repr' x
  rw [OrthonormalBasis.coe_mk, Fin.sum_univ_three] at expansion
  exact expansion.symm

theorem frenetFrameDifferentiable (domain : IsOpen I) (smooth : ContDiffOn ℝ ∞ r I)
    (inside : s ∈ I) (positive : 0 < curveCurvature r s) :
    DifferentiableAt ℝ (deriv r) s ∧ DifferentiableAt ℝ (principalNormal r) s ∧
    DifferentiableAt ℝ (curveBinormal r) s := by
  have first := ((contDiffOn_infty_iff_deriv_of_isOpen domain).mp smooth).2
  obtain ⟨tangent, second⟩ := (contDiffOn_infty_iff_deriv_of_isOpen domain).mp first
  have tangentAt := tangent.differentiableAt (domain.mem_nhds inside)
  have acceleration := ((contDiffOn_infty_iff_deriv_of_isOpen domain).mp second).1.differentiableAt
    (domain.mem_nhds inside)
  have normalAt : DifferentiableAt ℝ (principalNormal r) s :=
    ((acceleration.norm ℝ (norm_pos_iff.mp positive)).inv positive.ne').smul acceleration
  refine ⟨tangentAt, normalAt, differentiableAt_euclidean.mpr fun i => ?_⟩
  have component (t : ℝ) : (curveBinormal r t).ofLp i =
      deriv r t (i + 1) * principalNormal r t (i + 2) -
      deriv r t (i + 2) * principalNormal r t (i + 1) := by
    fin_cases i <;> rfl
  simp_rw [component]
  have du := differentiableAt_euclidean.mp tangentAt
  have dv := differentiableAt_euclidean.mp normalAt
  exact ((du _).mul (dv _)).sub ((du _).mul (dv _))

-- Differentiate a vanishing inner product of two frame vectors.
private theorem exchangeDerivative {u v : ℝ → EuclideanThreeSpace}
    (du : DifferentiableAt ℝ u s) (dv : DifferentiableAt ℝ v s)
    (orthogonal : ∀ᶠ t in 𝓝 s, ⟪u t, v t⟫ = 0) :
    ⟪u s, deriv v s⟫ = -⟪v s, deriv u s⟫ := by
  have constant : HasDerivAt (fun t => ⟪u t, v t⟫) 0 s :=
    (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq orthogonal
  have sum := (du.hasDerivAt.inner ℝ dv.hasDerivAt).unique constant
  rw [real_inner_comm (v s) (deriv u s)] at sum
  exact eq_neg_of_add_eq_zero_left sum

-- PDF 90:21–30. Expand the derivatives in the orthonormal frame.
-- Its off-diagonal coefficients come in opposite pairs.
theorem exercise_10_3_6_c_corrected (domain : IsOpen I) (smooth : ContDiffOn ℝ ∞ r I)
    (natural : arcLengthParametrization r I) (inside : s ∈ I) (positive : 0 < curveCurvature r s) :
    Orthonormal ℝ ![deriv r s, principalNormal r s, curveBinormal r s] ∧
    deriv (deriv r) s = curveCurvature r s • principalNormal r s ∧
    deriv (principalNormal r) s = -curveCurvature r s • deriv r s +
      curveTorsion r s • curveBinormal r s ∧
    deriv (curveBinormal r) s = -curveTorsion r s • principalNormal r s := by
  let tangent := deriv r
  let normal := principalNormal r
  let binormal := curveBinormal r
  obtain ⟨tangentSmooth, normalSmooth, binormalSmooth⟩ := frenetFrameDifferentiable domain smooth inside positive
  have turning := (exercise_10_3_6_b domain smooth natural inside).2.2.2
  have frame := frenetFrameOrthonormal domain smooth natural inside positive
  have nearby : ∀ᶠ t in 𝓝 s, Orthonormal ℝ ![tangent t, normal t, binormal t] := by
    have first := ((contDiffOn_infty_iff_deriv_of_isOpen domain).mp smooth).2
    have second := ((contDiffOn_infty_iff_deriv_of_isOpen domain).mp first).2
    have curvature : ContinuousAt (curveCurvature r) s :=
      (second.continuousOn.continuousAt (domain.mem_nhds inside)).norm
    filter_upwards [domain.mem_nhds inside, curvature.eventually (Ioi_mem_nhds positive)]
      with t member nonzero
    exact frenetFrameOrthonormal domain smooth natural member nonzero
  have normalSelf := unitVectorDerivativeOrthogonal normalSmooth
    (nearby.mono fun _ f => f.1 1)
  have binormalSelf := unitVectorDerivativeOrthogonal binormalSmooth
    (nearby.mono fun _ f => f.1 2)
  have normalAlongTangent := exchangeDerivative tangentSmooth normalSmooth
    (nearby.mono fun _ f => f.2 (show (0 : Fin 3) ≠ 1 by decide))
  have binormalAlongTangent := exchangeDerivative tangentSmooth binormalSmooth
    (nearby.mono fun _ f => f.2 (show (0 : Fin 3) ≠ 2 by decide))
  have binormalAlongNormal := exchangeDerivative normalSmooth binormalSmooth
    (nearby.mono fun _ f => f.2 (show (1 : Fin 3) ≠ 2 by decide))
  have normalLength : ‖normal s‖ = 1 := frame.1 1
  have orthogonal : ⟪binormal s, normal s⟫ = 0 := frame.2 (show (2 : Fin 3) ≠ 1 by decide)
  rw [turning, real_inner_smul_right, real_inner_self_eq_norm_sq, normalLength, one_pow,
    mul_one] at normalAlongTangent
  rw [turning, real_inner_smul_right, orthogonal, mul_zero, neg_zero] at binormalAlongTangent
  refine ⟨frame, turning, ?_, ?_⟩
  · have expansion := expandInFrame frame (deriv normal s)
    rw [normalAlongTangent, normalSelf, zero_smul, add_zero] at expansion
    exact expansion
  · have expansion := expandInFrame frame (deriv binormal s)
    rw [binormalAlongTangent, binormalAlongNormal, binormalSelf,
      zero_smul, zero_add, zero_smul, add_zero] at expansion
    exact expansion

-- A unit-speed line shows why the frame construction cannot work
-- at every point of an arbitrary smooth curve parametrized by length.
theorem exercise_10_3_6_c_obstruction :
    ∃ line : ℝ → EuclideanThreeSpace,
      ContDiff ℝ ∞ line ∧ arcLengthParametrization line Set.univ ∧
      ¬Orthonormal ℝ ![deriv line 0, principalNormal line 0, curveBinormal line 0] := by
  let axis : EuclideanThreeSpace := EuclideanSpace.single 0 (1 : ℝ)
  let line := fun t : ℝ => t • axis
  have length : ‖axis‖ = 1 := by simp [axis]
  have tangent : deriv line = fun _ => axis := by
    funext t
    simpa [line] using ((hasDerivAt_id' t).smul_const axis).deriv
  refine ⟨line, contDiff_id.smul_const axis, ?_, ?_⟩
  · intro s _
    exact Eventually.of_forall fun t => by simp [tangent, length]
  · intro frame
    have normal : ‖principalNormal line 0‖ = 1 := frame.1 1
    simp [principalNormal, tangent] at normal

abbrev FrenetFrameAndFormulas := @exercise_10_3_6_c_corrected
abbrev StraightLineHasNoPrincipalNormal := exercise_10_3_6_c_obstruction

end
end Zorich.MathematicalAnalysis2.Chapter10
