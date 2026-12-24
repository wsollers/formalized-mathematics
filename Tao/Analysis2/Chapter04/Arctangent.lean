import Tao.Analysis1.Chapter10.Inverse
import Tao.Analysis2.Chapter04.Tangent

/-! Exercise 4.7.8 (PDF 105). On a compact interval bracketing the
given target, use the continuous inverse theorem. Then apply the
inverse derivative theorem of Volume I. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Tao.Analysis1.Chapter09 Tao.Analysis1.Chapter10

def exercise_4_7_8_inverse := Function.invFunOn tangent tangentInterval

abbrev arctangent := exercise_4_7_8_inverse

theorem arctangentInvOn : InvOn arctangent tangent tangentInterval univ :=
  exercise_4_7_8_bij.invOn_invFunOn

theorem arctangentMapsTo : MapsTo arctangent univ tangentInterval :=
  (Set.BijOn.symm arctangentInvOn.symm exercise_4_7_8_bij).mapsTo

theorem tangentArctangent (y : ℝ) : tangent (arctangent y) = y :=
  arctangentInvOn.2 (mem_univ _)

theorem arctangentContinuous : Continuous arctangent := by
  apply continuous_iff_continuousAt.mpr
  intro y
  obtain ⟨a,ha,b,hb,h,hl,hu⟩ := tangentBracket y
  have hs := tangentBracketInside ha hb
  obtain ⟨_,g,hg,hi,hc,_⟩ := exercise_9_8_4 h (tangentContinuous.mono hs)
    (exercise_4_7_8_mono.mono hs)
  have he : EqOn arctangent g (Icc (tangent a) (tangent b)) := by
    intro z hz
    exact exercise_4_7_8_mono.injOn (arctangentMapsTo (mem_univ _)) (hs (hg hz))
      ((tangentArctangent z).trans (hi.2 hz).symm)
  exact (hc.congr he).continuousAt (Icc_mem_nhds hl hu)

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
