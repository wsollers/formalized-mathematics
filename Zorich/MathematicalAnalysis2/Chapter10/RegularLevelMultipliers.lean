import Zorich.MathematicalAnalysis2.Chapter10.ConstrainedTangent
import Zorich.MathematicalAnalysis2.Chapter10.KernelFactorization
import Zorich.MathematicalAnalysis2.Chapter10.ImplicitFunctionSmoothness

namespace Zorich.MathematicalAnalysis2.Chapter10
open Metric Set Filter Topology

universe u
variable {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {g : X → Y} {x₀ : X} {y₀ : Y}

-- Given a continuous linear right inverse S of g′(x₀), vary the
-- displacement z and correct in direction S y. The second partial
-- of the new equation is the identity at (0,0).
theorem kernelDirectionIsTangent (constraint : ContDiff ℝ 1 g)
    (point : g x₀ = y₀) (S : Y →L[ℝ] X)
    (right : Function.RightInverse S (fderiv ℝ g x₀))
    {h : X} (kernel : fderiv ℝ g x₀ h = 0) :
    surfaceTangent {x | g x = y₀} x₀ h := by
  let L := ContinuousLinearMap.fst ℝ X Y + S.comp (ContinuousLinearMap.snd ℝ X Y)
  let F := fun p => g (x₀ + L p) - y₀
  have smooth : ContDiff ℝ 1 F := (constraint.comp (contDiff_const.add L.contDiff)).sub contDiff_const
  have atCenter : fderiv ℝ F 0 = (fderiv ℝ g x₀).comp L := by
    have derivative := (constraint.differentiable (by simp) (x₀ + L 0)).hasFDerivAt
    have tangent := ((derivative.comp (0 : X × Y) (L.hasFDerivAt.const_add x₀)).sub_const y₀).fderiv
    simpa only [Function.comp_def, map_zero, add_zero] using tangent
  have vertical : secondPartialOperator (fderiv ℝ F 0) = ContinuousLinearMap.id ℝ Y := by
    rw [atCenter]
    apply ContinuousLinearMap.ext
    intro y
    change fderiv ℝ g x₀ (0 + S y) = y
    rw [zero_add, right y]
  have horizontal : firstPartialOperator (fderiv ℝ F 0) h = 0 := by
    rw [atCenter]
    change fderiv ℝ g x₀ (h + S 0) = 0
    rw [map_zero, add_zero, kernel]
  let W := implicitRectangle (0 : X × Y) 1 1
  have domain : IsOpen W := isOpen_ball.prod isOpen_ball
  have data : ImplicitHypotheses 0 1 1 F (fderiv ℝ F) := by
    refine ⟨zero_lt_one, zero_lt_one, by simp [F,point], smooth.continuous.continuousAt,
      ?_, (smooth.continuous_fderiv (by simp)).continuousAt, ?_⟩
    · intro p hp
      have tangent := (smooth.differentiable (by simp) p).hasFDerivAt
      exact ⟨domain.interior_eq.symm ▸ hp, fun k => F (p+k) - F p - fderiv ℝ F p k,
        fun _ _ => (add_sub_cancel _ _).symm,
        (hasFDerivAt_iff_isLittleO_nhds_zero.mp tangent).mono nhdsWithin_le_nhds⟩
    · rw [vertical]
      exact ⟨ContinuousLinearMap.id ℝ Y, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨U, near, V, _, correction, maps, subset, graph, value, continuous⟩ :=
    theorem_10_7 data
  let D := implicitDifferential (fderiv ℝ F 0)
  have tangent : HasFDerivAt correction D 0 :=
    operatorDerivativeOfExpansion (extension_10_7_2 data near maps subset graph value continuous)
  have stationary : D h = 0 := by
    change -(operatorInverse _ (firstPartialOperator (fderiv ℝ F 0) h)) = 0
    rw [horizontal, map_zero, neg_zero]
  -- After correction the displaced point stays on the level,
  -- and the differential preserves the chosen kernel direction.
  let chart := fun z => x₀ + (z + S (correction z))
  have through : chart 0 = x₀ := by
    simp [chart, show correction 0 = 0 from value.symm]
  have into : ∀ᶠ z in 𝓝 (0 : X), chart z ∈ {x | g x = y₀} := by
    filter_upwards [near] with z hz
    exact sub_eq_zero.mp ((graph z hz _ (maps hz)).mpr rfl)
  have derivative : HasFDerivAt chart (ContinuousLinearMap.id ℝ X + S.comp D) 0 :=
    ((hasFDerivAt_id (𝕜 := ℝ) (0 : X)).add (S.hasFDerivAt.comp 0 tangent)).const_add x₀
  have arc := surfaceTangentOfParameter into derivative h
  change surfaceTangent {x | g x = y₀} (chart 0) (h + S (D h)) at arc
  simpa only [through, stationary, map_zero, add_zero] using arc

-- PDF 123:11–15. Use (b) on the arcs just constructed and (a)
-- in its continuous form with a right inverse.
theorem exercise_10_7_6_c_corrected {f : X → ℝ}
    (objective : ContDiff ℝ 1 f) (constraint : ContDiff ℝ 1 g)
    (point : g x₀ = y₀) (extremum : IsLocalExtrOn f {x | g x = y₀} x₀)
    (S : Y →L[ℝ] X) (right : Function.RightInverse S (fderiv ℝ g x₀)) :
    ∃ L : Y →L[ℝ] ℝ, fderiv ℝ f x₀ = L.comp (fderiv ℝ g x₀) := by
  refine factorThroughSplitSurjection _ _ ?_ S right
  intro h kernel
  have tangent := kernelDirectionIsTangent constraint point S right (h := h) kernel
  exact (exercise_10_7_6_b objective constraint point extremum h tangent).1

abbrev LagrangeMultiplierAtRegularLevel := @exercise_10_7_6_c_corrected

end Zorich.MathematicalAnalysis2.Chapter10
