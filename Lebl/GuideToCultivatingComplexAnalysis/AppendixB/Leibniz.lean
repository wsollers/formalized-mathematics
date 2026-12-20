import Lebl.BasicAnalysis2.Chapter09.Logarithm
import Lebl.BasicAnalysis2.Chapter09.Parameters
import Lebl.BasicAnalysis2.Chapter09.Failures
import Lebl.BasicAnalysis2.Chapter09.OpenRectangle

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.AppendixB
open Lebl.BasicAnalysis2.Chapter09 Set
open scoped ContDiff

abbrev p276_l14 := p065_l24
abbrev DerivativeAndIntegralMayNotCommute := p276_l14
abbrev theorem_B_2_3 := @theorem_9_1_1
abbrev DifferentiateOnClosedRectangle := @theorem_B_2_3
abbrev p276_l39 := @p066_l16
abbrev LocalParameterDerivative := @p276_l39
abbrev p277_l31 := @p066_l69
abbrev UniformConvergenceOfSectionSlopes := @p277_l31
abbrev p277_l41 := @p066_l82
abbrev AverageOfSlopes := @p277_l41

abbrev example_B_2_4 := example_9_1_3
abbrev LogarithmOfTwoByIntegration := example_B_2_4
abbrev p277_l86 := logarithmic
abbrev ExtendedPowerQuotient := p277_l86
abbrev p277_l97 := p067_l40
abbrev ContinuousPrimitiveAtExponentZero := p277_l97
abbrev p277_l98 := @p067_l41
abbrev DifferentiateOnPositiveStrips := @p277_l98
abbrev p277_l99 := @p067_l43
abbrev InteriorReciprocalDerivative := @p277_l99
abbrev p277_l113 := p067_l56
abbrev IdentifyLogarithmicPrimitive := p277_l113
abbrev exercise_B_2_4_a := exercise_9_1_1_a
abbrev RemoveBothEndpointSingularities := exercise_B_2_4_a
abbrev exercise_B_2_4_b := exercise_9_1_1_b
abbrev JointExtensionOnUnitSquare := exercise_B_2_4_b
abbrev exercise_B_2_5 := @exercise_9_1_2
abbrev DifferentiateConvolutionWithCompactKernel := @exercise_B_2_5

theorem exercise_B_2_6_a {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) (z : f 0 = 0) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ x, f x = x*g x := by
  obtain ⟨g,c,e,_⟩ := exercise_9_1_3 h z
  exact ⟨g,c,e⟩
abbrev SmoothDivisionByTheCoordinate := @exercise_B_2_6_a

theorem exercise_B_2_6_b {f g : ℝ → ℝ} (c : ContDiff ℝ ∞ g)
    (e : ∀ x, f x = x*g x) (h : deriv f 0 ≠ 0) : g 0 ≠ 0 := by
  have d := (hasDerivAt_id' (0:ℝ)).fun_mul ((contDiff_infty_iff_deriv.mp c).1 0).hasDerivAt
  rw [funext e,d.deriv,one_mul,zero_mul,add_zero] at h
  exact h
abbrev NonzeroSlopeForcesNonzeroFactor := @exercise_B_2_6_b
abbrev p278_l31 := @p068_l24
abbrev RescaleThePrimitiveToUnitTime := @p278_l31

abbrev exercise_B_2_7 := @exercise_9_1_5
abbrev DifferentiateAllParameterCoordinates := @exercise_B_2_7
abbrev exercise_B_2_8_a := exercise_9_1_6_a
abbrev RationalIntegralAndDerivative := exercise_B_2_8_a
abbrev exercise_B_2_8_b := exercise_9_1_6_b
abbrev RationalPartialIncludingOrigin := exercise_B_2_8_b
abbrev exercise_B_2_8_c := exercise_9_1_6_c
abbrev IntegrablePartialWithWrongValue := exercise_B_2_8_c
abbrev exercise_B_2_9_a := exercise_9_1_7_a
abbrev ContinuousOscillatoryIntegrand := exercise_B_2_9_a
abbrev exercise_B_2_9_b := exercise_9_1_7_b
abbrev DiscontinuousOscillatoryPartial := exercise_B_2_9_b
abbrev exercise_B_2_9_c := exercise_9_1_7_c
abbrev ImproperDerivativeIntegralDiverges := exercise_B_2_9_c
abbrev exercise_B_2_10 := @exercise_9_1_8
abbrev DifferentiateOnBoundedOpenRectangle := @exercise_B_2_10

end Lebl.GuideToCultivatingComplexAnalysis.AppendixB
