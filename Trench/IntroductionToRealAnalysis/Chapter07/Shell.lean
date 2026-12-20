import Trench.IntroductionToRealAnalysis.Chapter07.Radial
import Mathlib.MeasureTheory.Constructions.HaarToSphere

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter07
open Lebl.BasicAnalysis2.Chapter10 MeasureTheory Metric Real Set WithLp
open Lebl.BasicAnalysis1.Chapter05 (continuousBridge)
open scoped Classical ENNReal

private abbrev Space3 := EuclideanSpace ℝ (Fin 3)
private def dist3 (x : X (Fin 3)) := ‖(toLp 2 x : Space3)‖

theorem exercise_7_3_19 :
    let T := {x : X (Fin 3) | dist3 x ∈ Icc 3 5}
    let f := fun x => exp ((dist3 x)^2)/dist3 x
    OnRegion T f ∧ RegionInt T f = 2*π*(exp 25-exp 9) := by
  intro T f
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  let U := toLp 2 ⁻¹' closedBall (0 : Space3) 5
  let V := toLp 2 ⁻¹' ball (0 : Space3) 3
  have c : IsCompact U := e.symm.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)
  have o : IsOpen V := isOpen_ball.preimage e.symm.continuous
  have b : Bornology.IsBounded V :=
    (e.symm.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall (0 : Space3) 3)).isBounded.subset
      (preimage_mono ball_subset_closedBall)
  have j := exercise_10_5_2 c.isBounded
    ((convex_closedBall (0 : Space3) 5).linear_preimage e.symm.toLinearEquiv.toLinearMap)
  have k := exercise_10_5_2 b
    ((convex_ball (0 : Space3) 3).linear_preimage e.symm.toLinearEquiv.toLinearMap)
  have w : T = U \ V := by
    ext x; simp [U,V,T,dist3,mem_closedBall,mem_ball,and_comm]
  have m : Jordan T := by rw [w]; exact exercise_7_3_4_b j k
  have l : IsCompact T := by rw [w]; exact c.inter_right o.isClosed_compl
  have C : Continuous dist3 := e.symm.continuous.norm
  have r := compactRegion l m (show ContinuousOn f T from
    (Real.continuous_exp.comp (C.pow 2)).continuousOn.div C.continuousOn (fun x hx => by linarith [hx.1]))
  let g := (Icc (3:ℝ) 5).indicator (fun t => exp (t^2)/t)
  have H : (∫ t in Ioi (0:ℝ), t^2*g t) = (exp 25-exp 9)/2 := by
    have v : (fun t => t^2*g t) = (Icc (3:ℝ) 5).indicator (fun t => exp (t^2)/t*t^2) := by
      ext t; by_cases h : t ∈ Icc (3:ℝ) 5 <;> simp [g,h,mul_comm]
    have a : ContinuousOn (fun t : ℝ => exp (t^2)/t*t^2) (Icc 3 5) :=
      (((by fun_prop : ContinuousOn (fun t => exp (t^2)) (Icc 3 5)).div continuousOn_id
        (fun _ h => by simp only [id_eq]; linarith [h.1])).mul (by fun_prop))
    rw [v,setIntegral_indicator measurableSet_Icc,
      inter_eq_self_of_subset_right (show Icc (3:ℝ) 5 ⊆ Ioi 0 from fun _ h => by
        exact lt_of_lt_of_le (by norm_num) h.1),integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (3:ℝ) ≤ 5),
      ← continuousBridge (by norm_num) a,exercise_7_3_19_radial.2]
  have D : T.indicator f = fun x => g (dist3 x) := by
    funext x; change (dist3 ⁻¹' Icc 3 5).indicator f x = g (dist3 x)
    simp only [indicator,g,mem_preimage,f]; split <;> simp_all only [if_pos,if_neg]
  refine ⟨r,?_⟩
  rw [regionBridge m r,← integral_indicator l.measurableSet,D]
  have P : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) :=
    PiLp.volume_preserving_toLp (Fin 3)
  have K := P.integral_comp (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding
    (fun x : Space3 => g ‖x‖)
  refine K.trans ((integral_fun_norm_addHaar (volume : Measure Space3) g).trans ?_)
  norm_num [measureReal_def,EuclideanSpace.volume_ball_fin_three,ENNReal.toReal_ofReal
    (show 0 ≤ π*4/3 by positivity),smul_eq_mul,nsmul_eq_mul,H]
  ring

abbrev ExponentialShellMass := @exercise_7_3_19 -- 526:44-53
end Trench.IntroductionToRealAnalysis.Chapter07
