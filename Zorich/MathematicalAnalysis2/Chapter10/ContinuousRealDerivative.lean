import Zorich.MathematicalAnalysis2.Chapter10.ContinuousDifferentiability
import Mathlib.Analysis.Calculus.Deriv.Slope

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Filter Topology

variable {U : Set ℝ} {f : ℝ → ℝ}

-- PDF 93:29–30. A linear map on the line multiplies by its value
-- at 1. In (10.26) every unit input gives the same absolute value.
theorem p093_l29 (A : continuousLinearSubspace ℝ ℝ ℝ) :
    (∀ h : ℝ, A.val h = A.val 1 * h) ∧ continuousLinearNorm ℝ ℝ ℝ A = |A.val 1| := by
  have scalar (h : ℝ) : A.val h = A.val 1 * h := by
    simpa only [smul_eq_mul, mul_one, mul_comm] using A.val.map_smul h (1 : ℝ)
  refine ⟨scalar, ?_⟩
  have norm : linearTransformationNorm A.val = ENNReal.ofReal |A.val 1| := by
    rw [(formula_10_26 A.val).1, (formula_10_26 A.val).2]
    apply le_antisymm
    · apply iSup₂_le
      intro h unit
      rw [scalar h, norm_mul, unit, mul_one, Real.norm_eq_abs]
    refine le_iSup₂_of_le (1 : ℝ) (show ‖(1 : ℝ)‖ = 1 from norm_one) ?_
    rw [Real.norm_eq_abs]
  rw [continuousLinearNorm, norm, ENNReal.toReal_ofReal (abs_nonneg _)]

-- PDF 93:30–32. Dividing (10.31) by h gives the ordinary numerical
-- derivative because the remainder divided by h tends to zero.
theorem numericalDerivativeOfLinearPart {x : ℝ} {A : continuousLinearSubspace ℝ ℝ ℝ}
    (differential : definition_10_3_2 U f x A) : HasDerivAt f (A.val 1) x := by
  obtain ⟨inside, α, equation, small⟩ := differential
  have approaches : Tendsto (fun h : ℝ => h) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have admissible : ∀ᶠ h : ℝ in 𝓝[≠] 0, h ∈ admissibleIncrements U x := by
    have shifted := approaches.const_add x
    rw [add_zero] at shifted
    filter_upwards [self_mem_nhdsWithin, shifted.eventually (mem_interior_iff_mem_nhds.mp inside)]
      with h nonzero member
    exact ⟨nonzero, member⟩
  have restricted : Tendsto (fun h : ℝ => h) (𝓝[≠] 0) (𝓝[admissibleIncrements U x] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨approaches, admissible⟩
  have ratio := ((p078_l49 U x α).mp small).comp restricted
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply ratio.congr'
  filter_upwards [admissible] with h member
  have nonzero := member.1
  change ‖α h‖ * ‖h‖⁻¹ = dist (h⁻¹ • (f (x + h) - f x)) (A.val 1)
  rw [equation h member.2, (p093_l29 A).1 h, smul_eq_mul, mul_add,
    mul_left_comm h⁻¹ _ h, inv_mul_cancel₀ nonzero, mul_one, dist_eq_norm,
    add_sub_cancel_left, norm_mul, norm_inv, mul_comm]

theorem p093_l30 (d : differentiableOnOpenSet ℝ U f) (x : U) :
    HasDerivAt f ((formula_10_51 d x).val 1) x :=
  numericalDerivativeOfLinearPart (derivativeMapping_at d x)

-- PDF 93:33–38. Evaluate the difference of derivatives at h.
theorem formula_10_52 (d : differentiableOnOpenSet ℝ U f) (x y : U) (h : ℝ) :
    (formula_10_51 d y - formula_10_51 d x).val h = (deriv f y - deriv f x) * h := by
  rw [(p093_l30 d y).deriv, (p093_l30 d x).deriv, sub_mul]
  exact congrArg₂ (· - ·) ((p093_l29 (formula_10_51 d y)).1 h)
    ((p093_l29 (formula_10_51 d x)).1 h)

-- PDF 93:39–42. The norm of the difference is the absolute value
-- of the difference of the numerical derivatives.
theorem p093_l39 (d : differentiableOnOpenSet ℝ U f) (x y : U) :
    continuousLinearNorm ℝ ℝ ℝ (formula_10_51 d y - formula_10_51 d x) =
      |deriv f y - deriv f x| := by
  rw [(p093_l29 _).2, formula_10_52 d x y 1, mul_one]

-- PDF 93:25–46. The two continuity conditions therefore coincide.
theorem example_10_4_1 (d : differentiableOnOpenSet ℝ U f) :
    formula_10_50 d.1 f ∈ p093_l15 ℝ d.1 ↔ Continuous (fun x : U => deriv f x) := by
  letI := p093_l09 ℝ ℝ ℝ
  have equal (x y : U) : dist (formula_10_51 d y) (formula_10_51 d x) =
      dist (deriv f y) (deriv f x) := by
    rw [dist_eq_norm, Real.dist_eq]
    exact p093_l39 d x y
  rw [p093_l20 d, Metric.continuous_iff, Metric.continuous_iff]
  simp_rw [equal]

abbrev LinearMapOnRealLine := @p093_l29
abbrev NumericalDerivativeFromDifferential := @p093_l30
abbrev RealDerivativeDifference := @formula_10_52
abbrev NormOfRealDerivativeDifference := @p093_l39
abbrev ContinuousRealDerivativeCriterion := @example_10_4_1

end
end Zorich.MathematicalAnalysis2.Chapter10
