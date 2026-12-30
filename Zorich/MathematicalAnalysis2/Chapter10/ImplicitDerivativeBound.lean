import Zorich.MathematicalAnalysis2.Chapter10.ImplicitIterationDerivative
import Zorich.MathematicalAnalysis2.Chapter10.InversePerturbationBound

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Metric Filter Topology

variable {K : Type*} [RCLike K] {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  [NormedAddCommGroup Z] [NormedSpace K Z]
variable {α β : ℝ} {F : X × Y → Z} {D : X × Y → (X × Y) →L[K] Z}

-- PDF 115:15–17. Apply the lower estimate of (10.54) to
-- the second coordinate of a binary product. Restricting the
-- two operators to the axis (0,k) cannot increase their distance.
theorem secondPartialDifference (A B : (X × Y) →L[K] Z) :
    ‖secondPartialOperator A - secondPartialOperator B‖ ≤ ‖A - B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro k
  have bound := (A - B).le_opNorm (0,k)
  rw [show ‖((0 : X),k)‖ = ‖k‖ by simp [Prod.norm_def]] at bound
  exact bound

theorem ImplicitHypotheses.secondPartialContinuous {p : X × Y}
    (data : ImplicitHypotheses p α β F D) :
    ContinuousAt (fun q => secondPartialOperator (D q)) p := by
  apply Metric.continuousAt_iff.mpr
  intro ε positive
  obtain ⟨δ, radius, near⟩ := Metric.continuousAt_iff.mp data.derivativeContinuous ε positive
  refine ⟨δ, radius, fun {q} close => ?_⟩
  have bound := near close
  rw [dist_eq_norm] at bound ⊢
  exact (secondPartialDifference (D q) (D p)).trans_lt bound

-- PDF 115:15–24. Multiply the continuous norm difference by
-- the fixed inverse norm. It vanishes at the origin, so the
-- same γ works for all x and y in the smaller product of balls.
theorem implicitDerivativeSmall (data : ImplicitIterationData α β F D)
    {ε : ℝ} (tolerance : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧ γ < min α β ∧
      ∀ x ∈ ball (0 : X) γ, ∀ y ∈ ball (0 : Y) γ,
        let bound := ‖implicitInverse data‖ *
          ‖secondPartialOperator (D 0) - secondPartialOperator (D (x,y))‖
        ‖implicitIterationDerivative data x y‖ ≤ bound ∧ bound < ε := by
  let estimate := fun q => ‖implicitInverse data‖ *
    ‖secondPartialOperator (D 0) - secondPartialOperator (D q)‖
  have continuous : ContinuousAt estimate 0 :=
    continuousAt_const.mul (continuousAt_const.sub data.secondPartialContinuous).norm
  have small : estimate 0 < ε := by simpa [estimate] using tolerance
  obtain ⟨δ, radius, near⟩ := Metric.mem_nhds_iff.mp (continuous.preimage_mem_nhds
    (gt_mem_nhds small))
  obtain ⟨γ, positive, smaller⟩ := exists_between
    (lt_min radius (lt_min data.firstRadius data.secondRadius))
  obtain ⟨close, narrow⟩ := lt_min_iff.mp smaller
  obtain ⟨left, right⟩ := lt_min_iff.mp narrow
  refine ⟨γ, positive, narrow, fun x hx y hy => ?_⟩
  have first := ball_subset_ball left.le hx
  have second := ball_subset_ball right.le hy
  constructor
  · rw [(formula_10_95 data first second).2]
    exact compositionNormBound _ _
  · have member : (x,y) ∈ ball (0 : X × Y) δ := by
      rw [mem_ball, Prod.dist_eq]
      exact max_lt (lt_trans hx close) (lt_trans hy close)
    exact near member

theorem formula_10_96 (data : ImplicitIterationData α β F D) :
    ∃ γ : ℝ, 0 < γ ∧ γ < min α β ∧
      ∀ x ∈ ball (0 : X) γ, ∀ y ∈ ball (0 : Y) γ,
        let bound := ‖implicitInverse data‖ *
          ‖secondPartialOperator (D 0) - secondPartialOperator (D (x,y))‖
        ‖implicitIterationDerivative data x y‖ ≤ bound ∧ bound < 1 / 2 :=
  implicitDerivativeSmall data (by norm_num)

abbrev UniformImplicitDerivativeBound := @formula_10_96

end
end Zorich.MathematicalAnalysis2.Chapter10
