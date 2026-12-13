import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.Length
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.RealDeriv

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

open Real

def helper_circle (t : ℝ) := Complex.exp (t*Complex.I)
noncomputable abbrev CirclePoint := @helper_circle

def exercise_6_18_phase (t : ℝ) := 2*π*(t*sin (1/t))
noncomputable abbrev OscillatingAngle := @exercise_6_18_phase

theorem helper_circle_range (F : ℝ → ℝ) (C : ContinuousOn F (Icc 0 (2*π)))
    (u v : ℝ) (hu : 0 ≤ u) (l : u ≤ v) (hv : v ≤ 2*π) (h : F u+2*π ≤ F v) :
    (CirclePoint ∘ F) '' Icc 0 (2*π) = Metric.sphere (0:ℂ) 1 := by
  rw [← Complex.range_exp_mul_I]
  apply Subset.antisymm
  · rintro _ ⟨x,_,rfl⟩; exact ⟨F x,rfl⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc l (C.mono (Icc_subset_Icc hu hv))
    (show toIocMod two_pi_pos (F u) x ∈ Icc (F u) (F v) from
      Icc_subset_Icc le_rfl h (Ioc_subset_Icc_self (toIocMod_mem_Ioc two_pi_pos _ _)))
  refine ⟨t,Icc_subset_Icc hu hv ht,?_⟩
  rw [Function.comp_apply,e,← sub_sub_cancel x (toIocMod _ _ _),self_sub_toIocMod]
  unfold CirclePoint helper_circle
  push_cast
  simpa only [zsmul_eq_mul] using Complex.exp_mul_I_periodic.sub_zsmul_eq (x := (x:ℂ)) (toIocDiv two_pi_pos (F u) x)
noncomputable abbrev CircleImageFromOneTurn := @helper_circle_range

theorem helper_angle_continuous : Continuous OscillatingAngle := by
  apply continuous_iff_continuousAt.mpr
  intro t
  unfold OscillatingAngle exercise_6_18_phase
  by_cases e : t = 0
  · subst t
    apply continuousAt_const.mul
    change Tendsto (fun t : ℝ => t*sin (1/t)) (𝓝 0) (𝓝 (0*sin (1/0)))
    rw [zero_mul]
    apply squeeze_zero_norm' _ (show Tendsto (fun t : ℝ => |t|) (𝓝 0) (𝓝 0) by
      simpa using (continuous_abs.continuousAt (x := (0:ℝ))).tendsto)
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  fun_prop (disch := assumption)
noncomputable abbrev ContinuityAtOscillatingEndpoint := @helper_angle_continuous

theorem exercise_6_18_range :
    CirclePoint '' Icc 0 (2*π) = Metric.sphere (0:ℂ) 1 ∧
    (fun t : ℝ => CirclePoint (2*t)) '' Icc 0 (2*π) = Metric.sphere (0:ℂ) 1 ∧
    (CirclePoint ∘ OscillatingAngle) '' Icc 0 (2*π) = Metric.sphere (0:ℂ) 1 := by
  refine ⟨helper_circle_range id continuousOn_id 0 (2*π) le_rfl two_pi_pos.le le_rfl (by simp),
    helper_circle_range (fun t => 2*t) (by fun_prop) 0 π le_rfl pi_pos.le
      (by linarith [pi_pos]) (by ring_nf; exact le_rfl),?_⟩
  let u := 1/(π/2+π)
  have p : 0 < π/2+π := by positivity
  have i : 1/6 ≤ u := (le_div_iff₀ p).mpr (by linarith [pi_lt_four])
  have j : u ≤ 2 := (div_le_iff₀ p).mpr (by linarith [pi_gt_three])
  apply helper_circle_range _ helper_angle_continuous.continuousOn u 2
    (by linarith) j (by linarith [pi_gt_three])
  unfold OscillatingAngle exercise_6_18_phase
  rw [show 1/u = π/2+π by unfold u; field_simp,sin_add_pi,sin_pi_div_two]
  nlinarith [mul_nonneg two_pi_pos.le (show 0 ≤ 2*sin (1/2) - (u*(-1)+1) by
    linarith [sin_ge_sub_cube (by norm_num : (0:ℝ) ≤ 1/2)])]
noncomputable abbrev ThreeParametrizationsOfTheUnitCircle := @exercise_6_18_range

theorem helper_circle_length (m : ℝ) (p : 0 ≤ m) :
    Rectifiable (fun t => CirclePoint (m*t)) 0 (2*π) ∧
    CurveLength (fun t => CirclePoint (m*t)) 0 (2*π) = m*(2*π) := by
  let v := fun t => CirclePoint (m*t)*(m*Complex.I)
  have D (t : ℝ) : HasDerivAt (fun u => CirclePoint (m*u)) (v t) t := by
    simpa [v,CirclePoint,helper_circle] using!
      ((((hasDerivAt_id' t).const_mul m).ofReal_comp.mul_const Complex.I).cexp)
  obtain ⟨H,E⟩ := theorem_6_27 (u := fun t => CirclePoint (m*t)) (v := v)
    two_pi_pos.le (fun t _ => (D t).continuousAt.continuousWithinAt) (fun t _ => D t)
    (fun t _ => ((D t).continuousAt.mul continuousAt_const).continuousWithinAt)
  have R : (fun t => ‖v t‖) = fun _ => m := by
    ext t
    unfold v CirclePoint helper_circle
    rw [norm_mul,Complex.norm_exp_ofReal_mul_I,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg p,Complex.norm_I,one_mul,mul_one]
  rw [R] at E
  exact ⟨H,E.trans ((helper_constant two_pi_pos.le (monotone_id.monotoneOn _) m).2.trans
    (by simp))⟩
noncomputable abbrev ConstantSpeedCircleLength := @helper_circle_length

theorem exercise_6_18_lengths :
    Rectifiable CirclePoint 0 (2*π) ∧ CurveLength CirclePoint 0 (2*π) = 2*π ∧
    Rectifiable (fun t => CirclePoint (2*t)) 0 (2*π) ∧
      CurveLength (fun t => CirclePoint (2*t)) 0 (2*π) = 4*π := by
  have A := helper_circle_length 1 zero_le_one
  simp only [one_mul] at A
  obtain ⟨B,E⟩ := helper_circle_length 2 (by norm_num)
  exact ⟨A.1,A.2,B,E.trans (by ring)⟩
noncomputable abbrev LengthsOfSingleAndDoubleTraversals := @exercise_6_18_lengths

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
