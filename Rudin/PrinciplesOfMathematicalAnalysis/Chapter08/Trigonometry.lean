import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.Circles
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section
open Real Chapter06

theorem trig_definitions (t : ℝ) :
    (cos t : ℂ) = (CirclePoint t + CirclePoint (-t))/2 ∧
    (sin t : ℂ) = (CirclePoint t - CirclePoint (-t))/(2*Complex.I) ∧
    CirclePoint t = cos t + sin t * Complex.I ∧ ‖CirclePoint t‖ = 1 := by
  have A (x : ℝ) : CirclePoint x = cos x + sin x * Complex.I := by
    simp [CirclePoint,helper_circle,Complex.exp_mul_I]
  refine ⟨?_,?_,A t,Complex.norm_exp_ofReal_mul_I t⟩
  · rw [A,A,cos_neg,sin_neg,Complex.ofReal_neg]; ring
  rw [A,A,cos_neg,sin_neg,Complex.ofReal_neg,eq_div_iff (by simp)]
  ring
noncomputable abbrev ExponentialTrigonometry := @trig_definitions

theorem trig_derivatives (t : ℝ) : cos 0 = 1 ∧ sin 0 = 0 ∧
    HasDerivAt cos (-sin t) t ∧ HasDerivAt sin (cos t) t :=
  ⟨cos_zero,sin_zero,hasDerivAt_cos t,hasDerivAt_sin t⟩
noncomputable abbrev TrigonometricDerivatives := @trig_derivatives

theorem first_zero : IsLeast {t : ℝ | 0 < t ∧ cos t = 0} (π/2) ∧
    sin (π/2) = 1 ∧ StrictMonoOn sin (Icc 0 (π/2)) := by
  refine ⟨⟨⟨pi_div_two_pos,cos_pi_div_two⟩,fun t ht => ?_⟩,sin_pi_div_two,
    strictMonoOn_sin.mono (Icc_subset_Icc (by linarith [pi_pos]) le_rfl)⟩
  exact le_of_not_gt (fun h => (cos_pos_of_mem_Ioo
    ⟨by linarith [ht.1,pi_pos],h⟩).ne' ht.2)
noncomputable abbrev FirstPositiveCosineZero := @first_zero

theorem quarter_turns : CirclePoint (π/2) = Complex.I ∧ CirclePoint π = -1 ∧
    CirclePoint (2*π) = 1 := by
  simp [fun t => (trig_definitions t).2.2.1]
noncomputable abbrev QuarterTurnValues := @quarter_turns

theorem theorem_8_7 :
    Function.Periodic Complex.exp (2*π*Complex.I) ∧
    Function.Periodic cos (2*π) ∧ Function.Periodic sin (2*π) ∧
    (∀ t ∈ Ioo 0 (2*π), CirclePoint t ≠ 1) ∧
    ∀ z : ℂ, ‖z‖ = 1 → ∃! t, t ∈ Ico 0 (2*π) ∧ CirclePoint t = z := by
  have A : InjOn CirclePoint (Ico 0 (2*π)) := by
    intro x hx y hy e
    exact Circle.exp_injOn_Ico (by simp) hx hy (Subtype.ext e)
  refine ⟨Complex.exp_periodic,cos_periodic,sin_periodic,fun t ht e => ?_,fun z hz => ?_⟩
  · exact ht.1.ne' (A ⟨ht.1.le,ht.2⟩ ⟨le_rfl,two_pi_pos⟩
      (by rw [e]; simp [CirclePoint,helper_circle]))
  obtain ⟨s,hs⟩ := Circle.exp_surjective (⟨z,mem_sphere_zero_iff_norm.mpr hz⟩ : Circle)
  have Q : CirclePoint (toIcoMod two_pi_pos 0 s) = z := by
    change (Circle.exp _ : ℂ) = z
    rw [toIcoMod, Circle.periodic_exp.sub_zsmul_eq,hs]
  exact ⟨_,⟨by simpa using toIcoMod_mem_Ico two_pi_pos 0 s,Q⟩,
    fun t h => A h.1 (by simpa using toIcoMod_mem_Ico two_pi_pos 0 s) (h.2.trans Q.symm)⟩
noncomputable abbrev ExponentialPeriodAndArguments := @theorem_8_7

theorem circle_arc {x : ℝ} (p : 0 ≤ x) :
    Rectifiable CirclePoint 0 x ∧ CurveLength CirclePoint 0 x = x := by
  let v := fun t => CirclePoint t * Complex.I
  have D (t : ℝ) : HasDerivAt CirclePoint (v t) t := by
    simpa [v,CirclePoint,helper_circle] using!
      (((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I).cexp)
  obtain ⟨H,E⟩ := theorem_6_27 (u := CirclePoint) (v := v)
    p (fun t _ => (D t).continuousAt.continuousWithinAt) (fun t _ => D t)
    (fun t _ => ((D t).continuousAt.mul continuousAt_const).continuousWithinAt)
  have R : (fun t => ‖v t‖) = fun _ => (1:ℝ) := by
    ext t
    simp [v,norm_mul,(trig_definitions t).2.2.2]
  rw [R] at E
  exact ⟨H,E.trans ((Chapter06.helper_constant p (monotone_id.monotoneOn _) 1).2.trans
    (by simp))⟩
noncomputable abbrev UnitCircleArcLength := @circle_arc
end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
