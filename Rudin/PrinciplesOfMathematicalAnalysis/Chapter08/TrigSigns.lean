import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section
open Real

theorem helper_trig_sign {x : ℝ} (p : 0 < x) (h : x < π/2) :
    0 < x*(1+2*cos x^2)-3*sin x*cos x := by
  let f := fun t : ℝ => t*(1+2*cos t^2)-3*sin t*cos t
  have F : StrictMonoOn f (Icc 0 x) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (by unfold f;fun_prop)
    rw [interior_Icc]
    intro y hy
    have a := hy.1
    have b := hy.2.trans h
    have S := sin_pos_of_pos_of_lt_pi a (b.trans (by linarith [pi_pos]))
    have C := cos_pos_of_mem_Ioo (show y ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos],b⟩)
    have U := lt_tan a b
    rw [tan_eq_sin_div_cos,lt_div_iff₀ C] at U
    have T := ((hasDerivAt_id' y).mul
      ((((hasDerivAt_cos y).pow 2).const_mul 2).const_add 1)).sub
      (((hasDerivAt_sin y).const_mul 3).mul (hasDerivAt_cos y))
    have E : deriv f y = 4*sin y*(sin y-y*cos y) := by
      refine T.deriv.trans ?_
      norm_num
      linear_combination -sin_sq_add_cos_sq y
    rw [E]
    exact mul_pos (by positivity) (sub_pos.mpr U)
  simpa [f] using F (left_mem_Icc.mpr p.le) (right_mem_Icc.mpr p.le) p
noncomputable abbrev TripleAngleAuxiliary := @helper_trig_sign

theorem exercise_8_18 {x : ℝ} (p : 0 < x) (h : x < π/2) :
    x^3 - sin x^2*tan x < 0 ∧ 2*x^2 - sin x^2 - x*tan x < 0 := by
  let f := fun y => cos y / sinc y ^ 3
  have S {y : ℝ} (a : 0 < y) (b : y ≤ x) := sin_pos_of_pos_of_lt_pi a
    (b.trans_lt (h.trans (by linarith [pi_pos])))
  have F : StrictAntiOn f (Icc 0 x) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · apply continuous_cos.continuousOn.div (continuous_sinc.pow 3).continuousOn
      intro y hy
      rcases hy.1.eq_or_lt with e|a
      · simp [← e]
      rw [Pi.pow_apply,sinc_of_ne_zero a.ne']
      exact pow_ne_zero _ (div_pos (S a hy.2) a).ne'
    rw [interior_Icc]
    intro y hy
    have a := hy.1
    have b := hy.2
    have s := S a b.le
    have W : f =ᶠ[𝓝 y] (fun t => cos t*t^3/sin t^3) := by
      filter_upwards [lt_mem_nhds a] with t ht
      simp only [f,sinc_of_ne_zero ht.ne',div_pow,div_div_eq_mul_div]
    have T := ((hasDerivAt_cos y).mul ((hasDerivAt_id' y).pow 3)).div
      ((hasDerivAt_sin y).pow 3) (pow_ne_zero _ s.ne')
    have E : deriv f y = -(y^2*(y*(1+2*cos y^2)-3*sin y*cos y))/sin y^4 := by
      rw [W.deriv_eq]
      convert! T.deriv using 1
      norm_num
      field_simp
      linear_combination y * sin_sq_add_cos_sq y
    rw [E]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (by positivity)
      (helper_trig_sign a (b.trans h)))) (by positivity)
  have U := F (left_mem_Icc.mpr p.le) (right_mem_Icc.mpr p.le) p
  have s := S p le_rfl
  have c := cos_pos_of_mem_Ioo (show x ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos],h⟩)
  simp [f,sinc_of_ne_zero p.ne'] at U
  have A : x^3 < sin x^2*tan x := by
    rw [tan_eq_sin_div_cos]
    field_simp at U ⊢
    linarith
  refine ⟨sub_neg.mpr A,?_⟩
  have T := mul_lt_mul_of_pos_left A p
  by_contra! V
  nlinarith [sq_nonneg (sin x^2-x*tan x),
    mul_self_le_mul_self (show 0 ≤ sin x^2+x*tan x by rw [tan_eq_sin_div_cos];positivity)
      (show sin x^2+x*tan x ≤ 2*x^2 by linarith)]
noncomputable abbrev TrigSigns := @exercise_8_18

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
