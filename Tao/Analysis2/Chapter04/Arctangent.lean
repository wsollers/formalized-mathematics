import Tao.Analysis1.Chapter10.Inverse
import Tao.Analysis2.Chapter04.PrincipalInverse

/-! Exercise 4.7.8 (PDF 105). Use continuity of the principal inverse
and the inverse derivative theorem of Volume I. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Tao.Analysis1.Chapter09 Tao.Analysis1.Chapter10

theorem exercise_4_7_8 (y : ℝ) :
    arctangent y ∈ tangentInterval ∧ tangent (arctangent y) = y ∧
    HasDerivAt arctangent (1/(1+y^2)) y := by
  have hx := arctangentMapsTo (mem_univ y)
  have he := tangentArctangent y
  refine ⟨hx,he,?_⟩
  have hd := exercise_4_7_8_derivative hx
  rw [he] at hd
  have hs : HasSlope tangentInterval tangent (arctangent y) (1+y^2) :=
    definition_10_1_1_iff.mpr ⟨hx,openCluster hx,hd.hasDerivWithinAt⟩
  have h := theorem_10_4_2 exercise_4_7_8_bij.mapsTo arctangentMapsTo
    arctangentInvOn he hs arctangentContinuous.continuousAt.continuousWithinAt (by positivity)
  exact hasDerivWithinAt_univ.mp (definition_10_1_1_iff.mp h).2.2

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
