import Zorich.MathematicalAnalysis2.Chapter10.CrossProductNorm
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

open scoped ContDiff
open Filter Topology

-- PDF 90:8–12. On each sufficiently short segment, the signed
-- length along the curve equals the increment of the parameter.
def arcLengthParametrization (r : ℝ → EuclideanThreeSpace) (I : Set ℝ) : Prop :=
  ∀ s ∈ I, ∀ᶠ t in 𝓝 s, (∫ u in s..t, ‖deriv r u‖) = t - s

-- PDF 90:13. Differentiate both expressions for the length
-- with respect to the moving endpoint.
theorem exercise_10_3_6_a {I : Set ℝ} (domain : IsOpen I)
    {r : ℝ → EuclideanThreeSpace} (smooth : ContDiffOn ℝ ∞ r I)
    (natural : arcLengthParametrization r I) {s : ℝ} (inside : s ∈ I) :
    ‖deriv r s‖ = 1 := by
  have speed : ContinuousOn (fun u => ‖deriv r u‖) I :=
    ((contDiffOn_infty_iff_deriv_of_isOpen domain).mp smooth).2.continuousOn.norm
  have length : HasDerivAt (fun t => ∫ u in s..t, ‖deriv r u‖) ‖deriv r s‖ s :=
    intervalIntegral.integral_hasDerivAt_right (by simp)
      (speed.stronglyMeasurableAtFilter domain s inside)
      (speed.continuousAt (domain.mem_nhds inside))
  have increment : HasDerivAt (fun t => t - s) 1 s := (hasDerivAt_id' s).sub_const s
  exact length.unique (increment.congr_of_eventuallyEq (natural s inside))

abbrev UnitTangentInNaturalParametrization := @exercise_10_3_6_a

end
end Zorich.MathematicalAnalysis2.Chapter10
