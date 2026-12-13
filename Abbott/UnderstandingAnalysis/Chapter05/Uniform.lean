import Abbott.UnderstandingAnalysis.Chapter05.Oscillating

namespace Abbott.UnderstandingAnalysis.Chapter05
open Set Filter Metric
open scoped Topology

variable {f g D G : ℝ → ℝ} {a b c d e L : ℝ} {A B : Set ℝ}
open Real Chapter04
noncomputable def fractional (x : ℝ) := x^(3/2:ℝ)*S x

theorem exercise_5_2_7_a : Differentiable ℝ fractional ∧ ¬ BddAbove ((fun x => |deriv fractional x|) '' Icc 0 1) := by
  have away : ∀ x : ℝ, x ≠ 0 → HasDerivAt fractional
      (3/2*x^((3/2:ℝ)-1)*S x+x^(3/2:ℝ)*(C x*(-1/x^2))) x :=
    fun x hx => (Real.hasDerivAt_rpow_const (Or.inl hx)).mul (sinAway hx)
  constructor
  · intro x
    by_cases h : x = 0
    · subst x
      suffices HasDerivAt fractional 0 0 from this.differentiableAt
      rw [theorem_P156L012]
      have t := (Real.continuousAt_rpow_const 0 (3/2-1) (Or.inr (by norm_num))).tendsto
      rw [Real.zero_rpow (by norm_num)] at t
      refine ((damped t S (fun _ => abs_sin_le_one _)).mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [Real.rpow_sub_one (show y ≠ 0 from hy)]
      simp [fractional,S,div_mul_eq_mul_div]
    exact (away x h).differentiableAt
  rintro ⟨M,hM⟩
  have t := tendsto_rpow_neg_nhdsGT_zero (by norm_num : (-1/2:ℝ)<0)
  obtain ⟨n,hn,hx⟩ := (((t.comp (phaseRight 0)).eventually (eventually_gt_atTop M)).and
    ((phaseRight 0).eventually (Ioo_mem_nhdsGT zero_lt_one))).exists
  let x := phase 0 (2*π) n
  have hp : 0 < x := hx.1
  have h : |deriv fractional x| ≤ M := hM (mem_image_of_mem _ (Ioo_subset_Icc_self hx))
  rw [(away x hp.ne').deriv,show S x = 0 from (phaseSine 0 n).trans sin_zero,
    show C x = 1 from (phaseCos 0 n).trans cos_zero,mul_zero,zero_add,one_mul,
    show x^(3/2:ℝ)*(-1/x^2) = -x^(-1/2:ℝ) by
      rw [show (-1/2:ℝ) = 3/2-2 by norm_num,Real.rpow_sub hp,Real.rpow_two]; ring,
    abs_neg,abs_of_pos (Real.rpow_pos_of_pos hp _)] at h
  exact (not_lt.mpr h) hn
abbrev FractionalOscillation := @exercise_5_2_7_a

def UniformDerivative (f D : ℝ → ℝ) (A : Set ℝ) := ∀ ε > 0, ∃ δ > 0,
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → |x-y| < δ → |(f x-f y)/(x-y)-D y| < ε

theorem exercise_5_2_8_a : UniformDerivative (fun x => x^2) (fun x => 2*x) univ ∧
    ¬ UniformDerivative (fun x => x^3) (fun x => 3*x^2) univ := by
  constructor
  · intro ε he
    refine ⟨ε,he,fun x _ y _ h p => ?_⟩
    rwa [show (x^2-y^2)/(x-y)-2*y = x-y by have := sub_ne_zero.mpr h; field_simp; ring]
  intro h
  obtain ⟨δ,hd,u⟩ := h 1 zero_lt_one
  let t := δ/2
  have ht : 0 < t := by unfold t; positivity
  have q := u (1/t+t) trivial (1/t) trivial (by linarith) (by
    rw [add_sub_cancel_left,abs_of_pos ht]; unfold t; linarith)
  rw [add_sub_cancel_left,show ((1/t+t)^3-(1/t)^3)/t-3*(1/t)^2 = 3+t^2 by field_simp; ring] at q
  nlinarith [(abs_lt.mp q).2]
abbrev UniformSquareNotCube := @exercise_5_2_8_a

theorem exercise_5_2_8_b (h : UniformDerivative f D A) : UniformContinuousOn D A := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε he
  obtain ⟨δ,hd,u⟩ := h (ε/2) (half_pos he)
  refine ⟨δ,hd,fun x hx y hy hxy => ?_⟩
  rw [Real.dist_eq] at *
  by_cases e : x = y
  · simp [e,he]
  have v := u y hy x hx (Ne.symm e) (by rwa [abs_sub_comm])
  rw [← neg_div_neg_eq,neg_sub,neg_sub] at v
  exact abs_lt.mpr (by constructor <;> linarith [(abs_lt.mp v).1,(abs_lt.mp v).2,
    (abs_lt.mp (u x hx y hy e hxy)).1,(abs_lt.mp (u x hx y hy e hxy)).2])
abbrev UniformSlopeContinuity := @exercise_5_2_8_b

theorem exercise_5_2_8_c : Differentiable ℝ (powerSin 2) ∧
    ¬ UniformDerivative (powerSin 2) (deriv (powerSin 2)) (Icc (-1) 1) :=
  ⟨theorem_P158L013.1,fun h => badDerivative
    (((exercise_5_2_8_b h).continuousOn 0 (by norm_num)).continuousAt
      (Icc_mem_nhds (by norm_num) zero_lt_one))⟩
abbrev CompactUniformCounterexample := @exercise_5_2_8_c

end Abbott.UnderstandingAnalysis.Chapter05
