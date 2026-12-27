import Tao.Analysis2.Chapter04.PrincipalInverse
import Tao.Analysis2.Chapter04.LogarithmInverse

/-! Exercise 4.7.8 (PDF 105). Apply the inverse derivative rule
proved in §4.5 to tangent at the principal preimage of y. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Filter

theorem exercise_4_7_8 (y : ℝ) :
    arctangent y ∈ tangentInterval ∧ tangent (arctangent y) = y ∧
    HasDerivAt arctangent (1/(1+y^2)) y := by
  have inside := arctangentMapsTo (mem_univ y)
  have inverse := tangentArctangent y
  have derivative := exercise_4_7_8_derivative inside
  rw [inverse] at derivative
  have positive : 0 < 1 + y^2 := by positivity
  refine ⟨inside, inverse, ?_⟩
  exact derivativeOfContinuousInverse (f := tangent) (Eventually.of_forall tangentArctangent)
    arctangentContinuous.continuousAt derivative positive.ne'

abbrev ArctangentDerivative := exercise_4_7_8

theorem arctangentZero : arctangent 0 = 0 := by
  have h : (0:ℝ) ∈ tangentInterval := ⟨by linarith [p104_l06.1],half_pos p104_l06.1⟩
  have he : tangent 0 = 0 := by
    rw [tangent,exercise_4_7_8_tan,theorem_4_7_2_e.1,zero_div]
  simpa only [he] using arctangentInvOn.1 h

theorem exercise_4_7_9_quarter : arctangent 1 = firstSineZero / 4 := by
  let t := firstSineZero / 4
  have ht : t ∈ tangentInterval :=
    ⟨by unfold t; linarith [p104_l06.1],by unfold t; linarith [p104_l06.1]⟩
  have h := (theorem_4_7_2_d t t).2
  rw [show t+t = firstSineZero/2 by unfold t; ring,exercise_4_7_3_hint.1] at h
  have hh : (Real.sin t - Real.cos t)^2 = 0 := by linarith [(theorem_4_7_2_a t).1]
  have he : tangent t = 1 := by
    rw [tangent,exercise_4_7_8_tan,sub_eq_zero.mp (sq_eq_zero_iff.mp hh),
      div_self (positiveCosine ht).ne']
  have hu := arctangentInvOn.1 ht
  rwa [he] at hu

abbrev ArctangentOneQuarterPi := exercise_4_7_9_quarter

end

end Tao.Analysis2.Chapter04
