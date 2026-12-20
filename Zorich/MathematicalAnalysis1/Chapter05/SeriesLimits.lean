import Zorich.MathematicalAnalysis1.Chapter05.TaylorProblems

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Set Real Filter Topology Asymptotics Chapter03
variable {n : ℕ}


-- A mean value point transfers a derivative error bound to the next order.
private theorem errorFromRate {r s : ℝ → ℝ} (z : r 0 = 0)
    (d : ∀ᶠ x in 𝓝 0, HasDerivAt r (s x) x)
    (h : s =O[𝓝 0] (fun x => x^n)) : r =O[𝓝 0] (fun x => x^(n+1)) := by
  obtain ⟨C,c,e⟩ := h.exists_pos
  obtain ⟨δ,p,H⟩ := Metric.eventually_nhds_iff.mp (d.and e.bound)
  apply IsBigO.of_bound C
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) p] with x hx
  by_cases a : 0 = x
  · subst x; simp [z]
  have X (t) (ht : t ∈ uIcc 0 x) : |t| ≤ |x| := by
    rw [mem_uIcc] at ht
    rcases ht with ht|ht <;> rw [abs_le] <;>
      constructor <;> linarith [ht.1,ht.2,le_abs_self x,neg_le_abs x]
  have U (t) (ht : t ∈ uIcc 0 x) := H (y := t) (by
    rw [Real.dist_eq,sub_zero]
    exact (X t ht).trans_lt (by simpa [Metric.mem_ball,Real.dist_eq] using hx))
  obtain ⟨t,m,q⟩ := signedStep (u := 0) (v := x) (g := s) a
    (fun y hy => (U y hy).1.continuousAt.continuousWithinAt)
    (fun y hy => (U y (Ioo_subset_Icc_self hy)).1)
  have P := Ioo_subset_Icc_self m
  rw [z,sub_zero,sub_zero] at q
  rw [q,norm_mul,pow_succ,norm_mul,norm_pow,mul_comm ‖x‖,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have L := (U t P).2
  rw [norm_pow] at L
  exact L.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (X t P) _) c.le)

def arcCoeff (n : ℕ) : ℝ := (p250_l98 n).1 / (p250_l98 n).2

private theorem arcProducts (n : ℕ) :
    (p250_l98 n).1 * (p250_l98 n).2 = (2*n).factorial := by
  induction n with
  | zero => simp [p250_l98]
  | succ n ih =>
    simp only [p250_l98,Finset.prod_range_succ] at ih ⊢
    rw [show 2*(n+1) = 2*n+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ,← ih]
    ring

private theorem arcFalling (n : ℕ) :
    falling (-1/2) n * (-1)^n / n.factorial = arcCoeff n := by
  have even : (0:ℝ) < (p250_l98 n).2 := by unfold p250_l98; simp only; positivity
  unfold arcCoeff
  rw [div_eq_div_iff (by positivity) even.ne']
  induction n with
  | zero => simp [falling,p250_l98]
  | succ i ih =>
    have h := ih (by unfold p250_l98; simp only; positivity)
    unfold falling p250_l98 at *
    simp only [Finset.prod_range_succ,Nat.cast_mul,Nat.cast_ofNat,
      Nat.factorial_succ,Nat.cast_succ] at *
    rw [pow_succ]
    linear_combination (2*(i:ℝ)+1)*(i+1) * h

-- 250:50-98 The binomial expansion uses the increment −x².
theorem example_5_3_18 (n : ℕ) :
    arcCoeff n / (2*n+1:ℝ) = ((p250_l98 n).1:ℝ)^2 / (2*n+1).factorial ∧
    (fun x => arcsin x - ∑ i ∈ Finset.range (n+1),
      arcCoeff i * x^(2*i+1)/(2*i+1:ℝ)) =O[𝓝 0] (fun x => x^(2*n+3)) := by
  constructor
  · rw [Nat.factorial_succ,← arcProducts]
    have a : (0:ℝ) < (p250_l98 n).1 := by unfold p250_l98; simp only; positivity
    have b : (0:ℝ) < (p250_l98 n).2 := by unfold p250_l98; simp only; positivity
    unfold arcCoeff
    push_cast; field_simp
  let S (x : ℝ) := ∑ i ∈ Finset.range (n+1), arcCoeff i * x^(2*i)
  have h : (fun x => (1-x^2:ℝ)^(-1/2:ℝ) - S x) =O[𝓝 0] (fun x => x^(2*n+2)) := by
    have l : Tendsto (fun x : ℝ => -(x^2)) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun x : ℝ => -(x^2)) by fun_prop).tendsto 0
    refine (((p165_l92 (-1/2) n).comp_tendsto l).congr_left ?_).trans ?_
    · intro x
      simp only [Function.comp_apply,sub_eq_add_neg,S]
      congr 2
      apply Finset.sum_congr rfl
      intro i _
      rw [← arcFalling,neg_pow,pow_mul]
      ring
    apply IsBigO.of_bound 1
    filter_upwards with x
    rw [Function.comp_apply,norm_pow,norm_neg,norm_pow,norm_pow,one_mul,← pow_mul]
    ring_nf
    exact le_rfl
  have D (x : ℝ) : HasDerivAt (fun x : ℝ => ∑ i ∈ Finset.range (n+1),
      arcCoeff i * x^(2*i+1)/(2*i+1:ℝ)) (S x) x := by
    apply HasDerivAt.fun_sum (A := fun i (x : ℝ) => arcCoeff i * x^(2*i+1)/(2*i+1:ℝ))
      (A' := fun i => arcCoeff i * x^(2*i))
    intro i _
    convert! (((hasDerivAt_id' x).pow (2*i+1)).const_mul (arcCoeff i)).div_const
      (2*i+1:ℝ) using 1
    push_cast; simp only [mul_one]
    field_simp
  apply errorFromRate (by simp) _ h
  filter_upwards [Ioo_mem_nhds neg_one_lt_zero zero_lt_one] with x hx
  have p := (Real.hasDerivAt_arcsin hx.1.ne' hx.2.ne).sub (D x)
  rw [show (-1/2:ℝ) = -(1/2) by ring,
    Real.rpow_neg (by nlinarith [hx.1,hx.2] : 0 ≤ 1-x^2),← Real.sqrt_eq_rpow]
  simpa only [one_div] using! p

-- 251:4-23 Divide both differences by x³.
theorem example_5_3_19 :
    Tendsto (fun x => (arctan x - sin x)/(tan x - arcsin x)) (𝓝[≠] 0) (𝓝 (-1)) := by
  have jet {f : ℝ → ℝ} {c : ℝ}
      (h : (fun x => f x - (x+c*x^3)) =o[𝓝 0] (fun x => x^3)) :
      Tendsto (fun x => (f x-x)/x^3) (𝓝[≠] 0) (𝓝 c) := by
    have T := (h.tendsto_div_nhds_zero.add_const c).mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
    rw [zero_add] at T
    apply T.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have ne : x ≠ 0 := hx
    field_simp
    ring
  have h := isLittleO_pow_pow (𝕜 := ℝ) (by decide : 3 < 5)
  have A := jet (f := arctan) (c := -1/3) (by
    refine ((example_5_3_17 1).trans_isLittleO h).congr_left ?_
    intro x; norm_num [Finset.sum_range_succ]; ring)
  have S := jet (f := sin) (c := -1/6) (by
    refine ((p165_l76 1).trans_isLittleO h).congr_left ?_
    intro x; norm_num [Finset.sum_range_succ,Nat.factorial]; ring)
  have T := jet (f := tan) (c := 1/3) (by
    apply example_5_3_12.2.congr_left
    intro x; ring)
  have B := jet (f := arcsin) (c := 1/6) (by
    refine ((example_5_3_18 1).2.trans_isLittleO h).congr_left ?_
    intro x; norm_num [Finset.sum_range_succ,arcCoeff,p250_l98,Finset.prod_range_succ]; ring)
  have l := (A.sub S).div (T.sub B) (by norm_num)
  norm_num at l
  apply l.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have ne : x ≠ 0 := hx
  simp only [Pi.div_apply]
  rw [← sub_div,← sub_div,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,
    div_div_div_cancel_right₀ (pow_ne_zero 3 ne)]

-- 251:28-30 Center the logarithm at its limiting exponent.
theorem exercise_5_3_2 :
    Tendsto (fun x : ℝ => x*(1/exp 1-(x/(x+1))^x)) atTop (𝓝 (-(1/(2*exp 1)))) := by
  let u (x : ℝ) := 1-x*log (1+x⁻¹)
  have r : (fun t => log (1+t)-(t-t^2/2)) =o[𝓝 0] (fun t : ℝ => t^2) := by
    apply ((p165_l84 2).trans_isLittleO (isLittleO_pow_pow (by decide : 2 < 3))).congr_left
    intro t; norm_num [Finset.sum_range_succ]; ring
  have H : Tendsto (fun x => x*u x) atTop (𝓝 (1/2)) := by
    have t := (r.tendsto_div_nhds_zero.comp tendsto_inv_atTop_zero).const_sub (1/2)
    rw [sub_zero] at t
    refine t.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    simp only [Function.comp_apply,u]
    field_simp
    ring
  have U : Tendsto u atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have t := H.mul tendsto_inv_atTop_zero
      rw [mul_zero] at t
      apply t.congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      field_simp
    filter_upwards [H.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with x hx
    show u x ≠ 0
    intro e
    simp [e] at hx
  have K : Tendsto (fun t => (exp t-1)/t) (𝓝[≠] 0) (𝓝 1) := by
    simpa [smul_eq_mul,div_eq_inv_mul] using
      hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_exp 0)
  have L := (H.mul (K.comp U)).const_mul (-(1/exp 1))
  rw [show -(1/exp 1)*(1/2*1) = -(1/(2*exp 1)) by ring] at L
  apply L.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),U.eventually self_mem_nhdsWithin] with x hx hn
  have ne : u x ≠ 0 := hn
  have E : (x/(x+1))^x = exp (u x)/exp 1 := by
    rw [Real.rpow_def_of_pos (by positivity),← Real.exp_sub,
      show x/(x+1) = (1+x⁻¹)⁻¹ by field_simp,Real.log_inv]
    unfold u
    ring_nf
  rw [E,Function.comp_apply]
  field_simp
  ring

abbrev ArcsineExpansion := @example_5_3_18
abbrev InverseTrigCancellation := @example_5_3_19
abbrev EulerPowerDifference := @exercise_5_3_2

end
end Zorich.MathematicalAnalysis1.Chapter05
