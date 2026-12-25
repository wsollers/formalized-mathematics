import Tao.Analysis2.Chapter04.PolynomialAnalyticity
import Mathlib.Analysis.Calculus.Deriv.Abs

/-! Examples 4.2.5 and 4.2.8 (PDF 82–83). -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Tao.Analysis1.Chapter09 Tao.Analysis1.Chapter10

theorem absoluteCubeSlope (x : ℝ) : HasDerivAt (fun y : ℝ => |y|^3) (3*x*|x|) x := by
  rcases lt_trichotomy x 0 with h|rfl|h
  · apply HasDerivAt.congr_deriv ((hasDerivAt_abs_neg h).fun_pow 3)
    norm_num [abs_of_neg h]
    ring
  · apply wholeD.mp
    apply (proposition_10_1_7 (mem_univ _) (punctureAdheres _)).mpr
    intro ε hε
    refine ⟨min 1 ε,lt_min zero_lt_one hε,fun y _ hy => ?_⟩
    rw [sub_zero] at hy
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
  · apply wholeD.mp
    apply (proposition_10_1_7 (mem_univ _) (punctureAdheres _)).mpr
    intro ε hε
    refine ⟨ε/3,by positivity,fun y _ hy => ?_⟩
    rw [sub_zero] at hy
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
    apply example_10_1_6
    have he : (fun y : ℝ => (6:ℝ)⁻¹ * (6 * |y|)) = fun y => |y| := by
      funext y
      ring
    rw [he] at hd
    exact ⟨_,wholeD.mpr hd⟩

abbrev AbsoluteCubeExactlyTwiceDifferentiable := example_4_2_5

theorem example_4_2_8 :
    ¬ RealAnalyticAt univ (fun x => |x|) 0 ∧
      ∀ a : ℝ, a ≠ 0 → RealAnalyticAt univ (fun x => |x|) a := by
  constructor
  · rintro ⟨r,c,h⟩
    exact not_differentiableAt_abs_zero (h.derivative (memCentered.mpr (by simpa using h.1))).differentiableAt
  · intro a ha
    let c (n : ℕ) := if n = 0 then |a| else if 0 < a then (1:ℝ) else -1
    refine ⟨|a|,truncated 1 c,finiteExpansion (abs_pos.mpr ha) (subset_univ _) 1 ?_⟩
    intro x hx
    rcases lt_or_gt_of_ne ha with h|h
    · have hx' : x < 0 := by
        have h₁ := hx.2
        rw [abs_of_neg h] at h₁
        linarith
      simp [c,Finset.sum_range_succ,abs_of_neg h,abs_of_neg hx',not_lt.mpr h.le]
      ring
    · have hx' : 0 < x := by
        have h₁ := hx.1
        rw [abs_of_pos h] at h₁
        linarith
      simp [c,Finset.sum_range_succ,abs_of_pos h,abs_of_pos hx',h]


abbrev AbsoluteValueAnalyticAwayFromZero := example_4_2_8

end

end Tao.Analysis2.Chapter04
