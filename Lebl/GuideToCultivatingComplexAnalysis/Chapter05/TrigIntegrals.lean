import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Applications
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter05
open Set Metric Complex Chapter02 Chapter03 Chapter04
open scoped Real

private lemma twoRootIntegral {a b : ℂ} (u : ‖a‖ < 1) (v : 1 < ‖b‖) :
    circleIntegral (fun z => 1/((z-a)*(z-b))) 0 1 = τ/(a-b) := by
  classical
  let D := fun z => (z-a)*(z-b)
  let F := (fun _ : ℂ => (1:ℂ))/D
  have n : a ≠ b := fun e => (u.trans v).ne (congrArg norm e)
  have A : AnalyticAt ℂ D a :=
    (analyticAt_id.sub analyticAt_const).mul (analyticAt_id.sub analyticAt_const)
  have E : deriv D a = a-b := by
    simpa [D] using (((hasDerivAt_id' a).sub_const a).mul
      ((hasDerivAt_id' a).sub_const b)).deriv
  have S : SimpleZero D a := ⟨one_pos,A,by simpa using A.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp [D]) (by rw [E]; exact sub_ne_zero.mpr n)⟩
  have r : Res F a = 1/(a-b) := by
    unfold F
    rw [proposition_5_3_5 analyticAt_const S,E]
  have i := mem_ball_zero_iff.mpr u
  have j : b ∉ closedBall (0:ℂ) 1 := fun h => v.not_ge (mem_closedBall_zero_iff.mp h)
  let P : Finset ℂ := {a,b}
  have h : Holomorphic F (univ \ ↑P) := by
    intro z hz
    have k : z ≠ a ∧ z ≠ b := by simpa [P] using hz.2
    exact (differentiableAt_const _).div
      (((differentiableAt_fun_id.sub_const a).mul (differentiableAt_fun_id.sub_const b)))
        (mul_ne_zero (sub_ne_zero.mpr k.1) (sub_ne_zero.mpr k.2))
  have t : sphere (0:ℂ) 1 ⊆ univ \ ↑P := by
    intro z hz
    refine ⟨trivial,?_⟩
    have k : ‖z‖ = 1 := by simpa [mem_sphere] using hz
    simp only [P,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton]
    rintro (rfl|rfl)
    · exact u.ne k
    · exact v.ne k.symm
  obtain ⟨c,l,_⟩ := circleData (p := (0:ℂ)) one_pos (subset_univ _)
  have q := theorem_5_3_2 P isOpen_univ (subset_univ _) (subset_univ _) c.1 l
    (by rwa [roundTrace]) h
  rw [roundAlong,show P = {a,b} from rfl,Finset.sum_insert (by simpa using n),
    Finset.sum_singleton,(exercise_4_1_6 _ _).1 i,(exercise_4_1_6 _ _).2 j,
    zero_mul,add_zero,one_mul,r] at q
  exact ((inv_mul_eq_iff_eq_mul₀ tau_ne).mp q).trans (by ring)

theorem example_5_3_7 {c : ℝ} (h : 1 < c) :
    (∫ t in (0:ℝ)..2*π, 1/(c+Real.cos t)) = 2*π/Real.sqrt (c^2-1) := by
  let s := Real.sqrt (c^2-1)
  have k : 0 < c^2-1 := by nlinarith
  have u : 0 < s := Real.sqrt_pos.mpr k
  have q : s^2 = c^2-1 := Real.sq_sqrt k.le
  let a : ℂ := -c+s
  let b : ℂ := -c-s
  have i : ‖a‖ < 1 := by
    rw [show a = ((-c+s:ℝ):ℂ) by push_cast; rfl,norm_real,Real.norm_eq_abs,abs_lt]
    constructor <;> nlinarith
  have j : 1 < ‖b‖ := by
    rw [show b = ((-c-s:ℝ):ℂ) by push_cast; rfl,norm_real,Real.norm_eq_abs]
    linarith [neg_le_abs (-c-s)]
  let F := fun z => 1/((z-a)*(z-b))
  have E : Complex.ofReal (∫ t in (0:ℝ)..2*π, 1/(c+Real.cos t)) = -2*I*circleIntegral F 0 1 := by
    rw [← intervalIntegral.integral_ofReal,circleIntegral,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    let z := exp (t*I)
    have m : z ≠ 0 := exp_ne_zero _
    have L : (z-a)*(z-b) = 2*z*((c:ℂ)+Real.cos t) := by
      have Q : (s:ℂ)^2 = (c:ℂ)^2-1 := by exact_mod_cast q
      rw [show (Real.cos t:ℂ) = (z+1/z)/2 from (p135_l04 t).2.1]
      unfold a b
      rw [show (z-(-c+s))*(z-(-c-s)) = (z+c)^2-(s:ℂ)^2 by ring,Q]
      field_simp
      <;> ring
    dsimp only; rw [deriv_circleMap,smul_eq_mul,show circleMap 0 1 t = z by simp [circleMap_zero,z]]
    change ((1/(c+Real.cos t):ℝ):ℂ) = -2*I*(z*I*(1/((z-a)*(z-b))))
    rw [L,ofReal_div,ofReal_one,ofReal_add]
    have l : (c:ℂ)+Real.cos t ≠ 0 := by
      exact_mod_cast (show c+Real.cos t ≠ 0 by linarith [Real.neg_one_le_cos t])
    rw [show -2*I*(z*I*(1/(2*z*((c:ℂ)+Real.cos t)))) =
      -I^2*(2*z)/(2*z*((c:ℂ)+Real.cos t)) by ring,I_sq]
    field_simp
    <;> ring
  apply ofReal_injective
  rw [E,show circleIntegral F 0 1 = _ from twoRootIntegral i j,
    show a-b = 2*(s:ℂ) by unfold a b; ring,τ]
  change _ = ((2*π/s:ℝ):ℂ)
  push_cast
  rw [show -2*I*(2*(π:ℂ)*I/(2*s)) = -I^2*(2*(π:ℂ)/s) by ring,I_sq]
  ring
abbrev ShiftedCosineResidue := @example_5_3_7

private lemma positiveCos (t : ℝ) : 2+Real.cos t ≠ 0 := by
  linarith [Real.neg_one_le_cos t]

private lemma kernelContinuous : Continuous (fun t => 1/(2+Real.cos t)) :=
  continuous_const.div (continuous_const.add Real.continuous_cos) positiveCos

private lemma kernelIntegral :
    (∫ t in (0:ℝ)..2*π, 1/(2+Real.cos t)) = 2*π/Real.sqrt 3 := by
  simpa using (show (∫ t in (0:ℝ)..2*π, 1/(2+Real.cos t)) = _ from
    example_5_3_7 (by norm_num : (1:ℝ) < 2)).trans
      (by norm_num : 2*π/Real.sqrt (2^2-1) = 2*π/Real.sqrt 3)

theorem exercise_5_3_7_a :
    (∫ t in (0:ℝ)..2*π, Real.cos t/(2+Real.cos t)) = 2*π-4*π/Real.sqrt 3 := by
  have e (t) : Real.cos t/(2+Real.cos t) = 1-2*(1/(2+Real.cos t)) := by
    field_simp [positiveCos t]
    <;> ring
  simp_rw [e]
  erw [intervalIntegral.integral_sub intervalIntegrable_const
    ((continuous_const.mul kernelContinuous).intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,kernelIntegral,smul_eq_mul]
  ring
abbrev CosineQuotientIntegral := exercise_5_3_7_a

theorem exercise_5_3_7_b :
    (∫ t in (0:ℝ)..π, Real.sin t^2/(2+Real.cos t)) = π*(2-Real.sqrt 3) := by
  have e (t : ℝ) : Real.sin t^2/(2+Real.cos t) = 2-Real.cos t-3*(1/(2+Real.cos t)) := by
    field_simp [positiveCos t]
    <;> nlinarith [Real.sin_sq_add_cos_sq t]
  have B : (∫ t in (0:ℝ)..π, 1/(2+Real.cos t)) = π/Real.sqrt 3 := by
    have u := intervalIntegral.integral_comp_sub_left (fun t => 1/(2+Real.cos t))
      (a := 0) (b := π) (2*π)
    simp only [Real.cos_two_pi_sub,show 2*π-π = π by ring,sub_zero] at u
    have v := intervalIntegral.integral_add_adjacent_intervals
      (kernelContinuous.intervalIntegrable (μ := MeasureTheory.volume) 0 π) (kernelContinuous.intervalIntegrable π (2*π))
    rw [← u,kernelIntegral] at v
    linear_combination v/2
  simp_rw [e]
  erw [intervalIntegral.integral_sub
    ((continuous_const.sub Real.continuous_cos).intervalIntegrable _ _)
    ((continuous_const.mul kernelContinuous).intervalIntegrable _ _),
    intervalIntegral.integral_sub intervalIntegrable_const (Real.continuous_cos.intervalIntegrable _ _),
    intervalIntegral.integral_const,integral_cos,Real.sin_pi,Real.sin_zero,
    intervalIntegral.integral_const_mul,B,smul_eq_mul]
  field_simp [show Real.sqrt 3 ≠ 0 by positivity]
  <;> nlinarith [congrArg (π * ·) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))]
abbrev SineSquareQuotientIntegral := exercise_5_3_7_b

end Lebl.GuideToCultivatingComplexAnalysis.Chapter05
