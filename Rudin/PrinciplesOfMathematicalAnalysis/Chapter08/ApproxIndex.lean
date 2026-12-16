import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.Stability
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.Density

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section

open Real
variable {f g : ℝ → ℂ}

theorem helper_trig_smooth (hg : TrigonometricPolynomial g) :
    ContDiff ℝ 1 g ∧ g 0 = g (2 * π) := by
  obtain ⟨N, a, b, e⟩ := hg
  constructor
  · rw [funext e]
    have co : ContDiff ℝ 1 (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
    simp only [← Complex.ofRealCLM_apply]
    fun_prop
  · rw [e, e]
    have S (n : ℕ) : sin (n * (2 * π)) = 0 := by simpa using sin_add_nat_mul_two_pi 0 n
    simp only [mul_zero, cos_zero, sin_zero, cos_nat_mul_two_pi, S]
noncomputable abbrev SmoothClosedTrigPolynomial := @helper_trig_smooth

theorem exercise_8_26_exists (hf : ContinuousOn f (Icc 0 (2 * π))) (h : f 0 = f (2 * π))
    (hn : ∀ t ∈ Icc 0 (2 * π), f t ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ t ∈ Icc 0 (2 * π), δ < ‖f t‖) ∧
      ∃ g, TrigonometricPolynomial g ∧ ∀ t ∈ Icc 0 (2 * π), ‖g t - f t‖ < δ / 4 := by
  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr two_pi_pos.le) hf.norm
  have p : 0 < ‖f x‖ := norm_pos_iff.mpr (hn x hx)
  refine ⟨‖f x‖ / 2, by positivity, fun t ht => (half_lt_self p).trans_le (hm ht), ?_⟩
  letI : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  let F := AddCircle.liftIco (2 * π) 0 f
  have C : Continuous F := AddCircle.liftIco_zero_continuous h hf
  have P : Function.Periodic (fun t : ℝ => F t) (2 * π) := by
    intro t
    simp only [AddCircle.coe_add_period]
  obtain ⟨g, hg, H⟩ := theorem_8_15 (C.comp (by fun_prop : Continuous
    (fun t : ℝ => (t : AddCircle (2 * π))))) P (show 0 < ‖f x‖ / 2 / 4 by positivity)
  refine ⟨g, hg, fun t ht => ?_⟩
  have E : F t = f t := by
    rcases ht.2.eq_or_lt with e | l
    · rw [e, AddCircle.coe_period, ← h, ← AddCircle.coe_zero (p := 2 * π)]
      exact AddCircle.liftIco_zero_coe_apply ⟨le_rfl, two_pi_pos⟩
    exact AddCircle.liftIco_zero_coe_apply ⟨ht.1, l⟩
  rw [← E]
  exact H t
noncomputable abbrev CloseTrigApproximation := @exercise_8_26_exists

theorem exercise_8_26 (hf : ContinuousOn f (Icc 0 (2 * π))) (h : f 0 = f (2 * π))
    {δ : ℝ} (p : 0 < δ) (m : ∀ t ∈ Icc 0 (2 * π), δ < ‖f t‖)
    (hg : TrigonometricPolynomial g) (s : ∀ t ∈ Icc 0 (2 * π), ‖g t - f t‖ < δ / 4) :
    (∀ t ∈ Icc 0 (2 * π), g t ≠ 0) ∧
    (∫ t in (0:ℝ)..2 * π, deriv g t / g t) / (2 * π * Complex.I) =
      helper_index 0 (2 * π) f := by
  obtain ⟨C, k⟩ := helper_trig_smooth hg
  have S : ∀ t ∈ Icc 0 (2 * π), ‖g t - f t‖ < ‖f t‖ := fun t ht => by
    linarith [s t ht, m t ht]
  have N : ∀ t ∈ Icc 0 (2 * π), g t ≠ 0 := by
    intro t ht z
    simpa [z] using S t ht
  refine ⟨N, ?_⟩
  rw [← exercise_8_23_lift two_pi_pos.le C.continuous.continuousOn N
    C.continuous_deriv_one.continuousOn (fun t _ =>
      ((C.differentiable one_ne_zero) t).hasDerivAt.hasDerivWithinAt)]
  exact exercise_8_25 two_pi_pos.le hf h C.continuous.continuousOn k S
noncomputable abbrev ContinuousIndex := @exercise_8_26

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
