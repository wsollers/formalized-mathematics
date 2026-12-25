import Tao.Analysis2.Chapter04.IteratedDerivative
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.IntervalCases

/-! Example 4.2.5 (PDF 82). At zero use the first-order remainder estimate
for each of the two derivatives. Elsewhere use the sign of the argument. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set

private lemma zeroSlopeFromEstimate {f : ℝ → ℝ} (atZero : f 0 = 0)
    (estimate : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ y : ℝ, |y| ≤ δ → |f y| ≤ ε * |y|) :
    HasDerivAt f 0 0 := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε positive
  obtain ⟨δ, radius, bound⟩ := estimate ε positive
  refine Metric.eventually_nhds_iff.mpr ⟨δ, radius, fun y near => ?_⟩
  rw [Real.dist_eq, sub_zero] at near
  simpa [atZero, Real.norm_eq_abs] using bound y near.le

theorem absoluteCubeSlope (x : ℝ) : HasDerivAt (fun y : ℝ => |y|^3) (3*x*|x|) x := by
  rcases lt_trichotomy x 0 with h|rfl|h
  · apply HasDerivAt.congr_deriv ((hasDerivAt_abs_neg h).fun_pow 3)
    norm_num [abs_of_neg h]
    ring
  · simp only [abs_zero, mul_zero]
    apply zeroSlopeFromEstimate (by simp)
    intro ε hε
    refine ⟨min 1 ε,lt_min zero_lt_one hε,fun y hy => ?_⟩
    obtain ⟨hu,hv⟩ := le_min_iff.mp hy
    have h : |y|^2 ≤ ε := calc
      _ = |y| * |y| := sq _
      _ ≤ |y| := mul_le_of_le_one_right (abs_nonneg _) hu
      _ ≤ _ := hv
    simpa [abs_pow,pow_succ] using mul_le_mul_of_nonneg_right h (abs_nonneg _)
  · apply HasDerivAt.congr_deriv ((hasDerivAt_abs_pos h).fun_pow 3)
    norm_num [abs_of_pos h]
    ring

theorem absoluteCubeSecondSlope (x : ℝ) :
    HasDerivAt (fun y : ℝ => 3*y*|y|) (6*|x|) x := by
  rcases lt_trichotomy x 0 with h|rfl|h
  · apply HasDerivAt.congr_deriv (((hasDerivAt_id' x).const_mul 3).mul (hasDerivAt_abs_neg h))
    simp [abs_of_neg h]
    ring
  · simp only [abs_zero, mul_zero]
    apply zeroSlopeFromEstimate (by simp)
    intro ε hε
    refine ⟨ε/3,by positivity,fun y hy => ?_⟩
    have h : 3*|y| ≤ ε := by linarith
    simpa [abs_mul] using mul_le_mul_of_nonneg_right h (abs_nonneg _)
  · apply HasDerivAt.congr_deriv (((hasDerivAt_id' x).const_mul 3).mul (hasDerivAt_abs_pos h))
    simp [abs_of_pos h]
    ring

theorem example_4_2_5 :
    DifferentiableTimes univ (fun x : ℝ => |x|^3) 2 ∧
    DerivativeOn univ (fun x : ℝ => |x|^3) 2 = (fun x => 6*|x|) ∧
    ¬ DifferentiableTimes univ (fun x : ℝ => |x|^3) 3 := by
  let f (x : ℝ) := |x|^3
  have h₁ : DerivativeOn univ f 1 = fun x => 3*x*|x| := by
    funext x
    rw [(p082_l34 univ f 0).2.2.1,derivWithin_univ]
    exact (absoluteCubeSlope x).deriv
  have h₂ : DerivativeOn univ f 2 = fun x => 6*|x| := by
    funext x
    rw [(p082_l34 univ f 1).2.2.1,h₁,derivWithin_univ]
    exact (absoluteCubeSecondSlope x).deriv
  refine ⟨?_,h₂,?_⟩
  · intro j hj x _
    interval_cases j
    · exact ⟨_,relativeSlopeOnLine (absoluteCubeSlope x)⟩
    · change RelativeDifferentiable univ (DerivativeOn univ f 1) x
      rw [h₁]
      exact ⟨_,relativeSlopeOnLine (absoluteCubeSecondSlope x)⟩
  · intro h
    obtain ⟨L,hL⟩ := h 2 (by norm_num) 0 (mem_univ _)
    change RelativeSlope univ (DerivativeOn univ f 2) 0 L at hL
    rw [h₂] at hL
    have hd := (hasDerivWithinAt_univ.mp hL.2.2).const_mul (6:ℝ)⁻¹
    apply not_differentiableAt_abs_zero
    have he : (fun y : ℝ => (6:ℝ)⁻¹ * (6 * |y|)) = fun y => |y| := by
      funext y
      ring
    rw [he] at hd
    exact hd.differentiableAt

abbrev AbsoluteCubeExactlyTwiceDifferentiable := example_4_2_5

end

end Tao.Analysis2.Chapter04
