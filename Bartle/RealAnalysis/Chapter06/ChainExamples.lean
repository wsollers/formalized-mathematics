import Bartle.RealAnalysis.Chapter06.Derivative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

namespace Bartle.RealAnalysis.Chapter06
noncomputable section
open Set Real Filter Topology Chapter04 Chapter05
variable {f : ℝ → ℝ} {x d : ℝ} {A : Set ℝ}

theorem example_6_1_7_a (n : ℕ) (h : HasDerivWithinAt f d A x) :
    HasDerivWithinAt (fun t => f t^n) (n*f x^(n-1)*d) A x :=
  (hasDerivAt_pow n (f x)).comp_hasDerivWithinAt x h

theorem example_6_1_7_b (h : HasDerivWithinAt f d A x) (p : f x ≠ 0) :
    HasDerivWithinAt (fun t => 1/f t) (-d/f x^2) A x := by
  simp only [one_div]; exact h.inv p

theorem example_6_1_7_c (h : HasDerivWithinAt f d A x) (p : f x ≠ 0) :
    HasDerivWithinAt (fun t => |f t|) ((SignType.sign (f x) : ℝ)*d) A x :=
  (hasDerivAt_abs p).comp_hasDerivWithinAt x h

theorem flatAbs (z : f x = 0) : HasDerivAt (fun t => |f t|) 0 x ↔ HasDerivAt f 0 x := by
  simp only [← hasDerivWithinAt_univ, definition_6_1_1 (mem_univ x) (fullAccum x),
    z, abs_zero, sub_zero, abs_div, abs_abs]

theorem exercise_6_1_7 (h : HasDerivAt f d x) (z : f x = 0) :
    DifferentiableAt ℝ (fun t => |f t|) x ↔ d = 0 := by
  have m : IsLocalMin (fun t => |f t|) x := Eventually.of_forall fun t => by
    simpa [z] using abs_nonneg (f t)
  constructor
  · intro D
    have H := D.hasDerivAt
    rw [m.hasDerivAt_eq_zero H] at H
    exact h.unique ((flatAbs z).mp H)
  rintro rfl
  exact ((flatAbs z).mpr h).differentiableAt

theorem p175_l33 (x : ℝ) :
    (DifferentiableAt ℝ (fun t => |t^2-1|) x ↔ x ≠ 1 ∧ x ≠ -1) ∧
    (x ≠ 1 → x ≠ -1 → HasDerivAt (fun t => |t^2-1|) ((SignType.sign (x^2-1):ℝ)*(2*x)) x) := by
  have D := (p170_l55 x).sub_const 1
  by_cases h : x^2-1 = 0
  · have e : x = 1 ∨ x = -1 := by
      rcases mul_eq_zero.mp (show (x-1)*(x+1) = 0 by nlinarith) with a|a
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rw [exercise_6_1_7 D h]
    rcases e with rfl|rfl <;> norm_num
  have t := hasDerivWithinAt_univ.mp (example_6_1_7_c D.hasDerivWithinAt h)
  exact ⟨iff_of_true t.differentiableAt ⟨by rintro rfl; norm_num at h,by rintro rfl; norm_num at h⟩,
    fun _ _ => t⟩

theorem figure_6_1_1 (x : ℝ) : |x^2-1| = if |x| ≤ 1 then 1-x^2 else x^2-1 := by
  split
  · rw [abs_of_nonpos (by nlinarith [sq_abs x,abs_nonneg x] : x^2-1 ≤ 0)]; ring
  exact abs_of_nonneg (by nlinarith [sq_abs x])

theorem p175_l45 (x : ℝ) : (cos x = 0 ↔ ∃ k : ℤ, x = (2*k+1)*π/2) ∧
    (sin x = 0 ↔ ∃ k : ℤ, (k:ℝ)*π = x) := ⟨Real.cos_eq_zero_iff, Real.sin_eq_zero_iff⟩

theorem example_6_1_7_d (x : ℝ) : HasDerivAt sin (cos x) x ∧ HasDerivAt cos (-sin x) x ∧
    (cos x ≠ 0 → HasDerivAt tan ((1/cos x)^2) x ∧
      HasDerivAt (fun t => 1/cos t) (1/cos x*tan x) x) := by
  refine ⟨Real.hasDerivAt_sin x,Real.hasDerivAt_cos x,fun h => ⟨?_,?_⟩⟩
  · simpa [div_pow] using Real.hasDerivAt_tan h
  convert (hasDerivAt_const x (1:ℝ)).div (Real.hasDerivAt_cos x) h using 1
  all_goals first | rfl | (rw [tan_eq_sin_div_cos]; field_simp [h]; ring)

theorem example_6_1_7_d_ii (h : sin x ≠ 0) :
    HasDerivAt (fun t => cos t / sin t) (-((1/sin x)^2)) x ∧
    HasDerivAt (fun t => 1/sin t) (-(1/sin x)*(cos x/sin x)) x := by
  constructor
  · convert (Real.hasDerivAt_cos x).div (Real.hasDerivAt_sin x) h using 1
    all_goals first | rfl | (field_simp [h]; nlinarith [sin_sq_add_cos_sq x])
  convert (hasDerivAt_const x (1:ℝ)).div (Real.hasDerivAt_sin x) h using 1
  all_goals first | rfl | (field_simp [h]; ring)

theorem flatBound (z : f 0 = 0) (b : ∀ x, |f x / x| ≤ |x|) : HasDerivAt f 0 0 := by
  rw [← hasDerivWithinAt_univ,p170_l39,z]
  simp only [sub_zero]
  exact absSqueeze (g := fun t => |t|) (by simpa using (inputLim univ 0).abs)
    (Eventually.of_forall b)

theorem damped (u : ℝ → ℝ) : HasDerivAt (fun t => t^2*sin (u t)) 0 0 := by
  apply flatBound (by simp)
  intro t
  by_cases h : t = 0
  · simp [h]
  rw [show t^2*sin (u t)/t = t*sin (u t) by field_simp, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)

abbrev ripple (t : ℝ) := t^2 * sin (1/t)

theorem example_6_1_7_e (x : ℝ) : HasDerivAt ripple
    (if x = 0 then 0 else 2*x*sin (1/x) - cos (1/x)) x := by
  split
  · subst x; exact damped (fun t => 1/t)
  have hx : x ≠ 0 := by assumption
  have h : HasDerivAt (fun t => 1/t) (-1/x^2) x := by simpa [neg_div,one_div] using hasDerivAt_inv hx
  convert (p170_l55 x).mul h.sin using 1
  all_goals first | rfl | (field_simp [hx]; ring)

theorem p176_l42 : Differentiable ℝ ripple ∧ NoLimit {0}ᶜ 0 (deriv ripple) ∧
    ¬ ContinuousAt (deriv ripple) 0 := by
  have bad : NoLimit {0}ᶜ 0 (deriv ripple) := by
    rintro ⟨L,t⟩
    apply exercise_4_2_4.1
    refine ⟨2*0-L, ((example_4_2_8_f.const_mul 2).sub t).congr' ?_⟩
    filter_upwards [inputs {0}ᶜ 0] with x hx
    simp only [(example_6_1_7_e x).deriv, if_neg hx.2]; ring
  exact ⟨fun x => (example_6_1_7_e x).differentiableAt,bad,
    fun h => bad ⟨_,puncture.mp h.continuousWithinAt⟩⟩

abbrev PowerComposition := @example_6_1_7_a
abbrev ReciprocalComposition := @example_6_1_7_b
abbrev AbsoluteComposition := @example_6_1_7_c
abbrev AbsoluteAtRoot := @exercise_6_1_7
abbrev FoldedParabola := @p175_l33
abbrev FoldedParabolaGraph := @figure_6_1_1
abbrev TrigonometricPoles := @p175_l45
abbrev CircularDerivatives := @example_6_1_7_d
abbrev CotangentCosecant := @example_6_1_7_d_ii
abbrev RippleDerivative := @example_6_1_7_e
abbrev DiscontinuousDerivative := @p176_l42

end
end Bartle.RealAnalysis.Chapter06
