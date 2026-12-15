import Bartle.RealAnalysis.Chapter03.Algebra

namespace Bartle.RealAnalysis.Chapter03
noncomputable section
open Filter Topology
variable {u v w : SeqR} {a b c : ℝ}

-- 79:31-43 SuccessorFraction
theorem exercise_3_2_1_a : Lim (fun n => (n:ℝ)/(n+1)) 1 := tendsto_natCast_div_add_atTop _
-- 79:42-43 SignedSuccessorFraction
theorem exercise_3_2_1_b : p066_l32 (fun n => (-1)^n*(n:ℝ)/(n+1)) := by
  rintro ⟨x,h⟩
  refine alternating ⟨_,(h.div exercise_3_2_1_a one_ne_zero).congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Pi.div_apply]
  field_simp
-- 375:9-9 HalfIndexLowerBound
theorem hint_3_2_1_c (x : ℝ) (h : 1 ≤ x) : x/2 ≤ x^2/(x+1) := by
  rw [le_div_iff₀ (by linarith)]; nlinarith
-- 79:44-46 SquareOverSuccessor
theorem exercise_3_2_1_c : p066_l32 (fun n => (n:ℝ)^2/(n+1)) := by
  apply escapes
  apply tendsto_atTop.2
  intro x
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max 1 (2*x)))]
    with n hn
  exact le_trans (by linarith [(max_le_iff.mp hn).2]) (hint_3_2_1_c n (max_le_iff.mp hn).1)
-- 79:44-46 TwiceSquarePlusThree
theorem exercise_3_2_1_d : Lim (fun n => (2*(n:ℝ)^2+3)/(n^2+1)) 2 := by
  apply (show Lim (fun n => 2+1/((n:ℝ)^2+1)) 2 by simpa using example_3_1_6_b.const_add 2).congr'
  filter_upwards with n; field_simp; ring

-- 79:47-48 DivergentSummands
theorem exercise_3_2_2_a : ∃ u v : SeqR, p066_l32 u ∧ p066_l32 v ∧ Lim (u+v) 0 := by
  refine ⟨fun n => n,fun n => -(n:ℝ),example_3_2_8_a,?_,?_⟩
  · rintro ⟨a,h⟩
    exact example_3_2_8_a ⟨-a,by simpa using h.neg⟩
  · simp only [Lim,Pi.add_def,add_neg_cancel]; exact tendsto_const_nhds
-- 79:47-48 DivergentFactors
theorem exercise_3_2_2_b : ∃ u v : SeqR, p066_l32 u ∧ p066_l32 v ∧ Lim (u*v) 1 := by
  refine ⟨_,_,alternating,alternating, tendsto_const_nhds.congr' ?_⟩
  filter_upwards with n; simp [← mul_pow]
-- 79:50-50 RecoverSummand
theorem exercise_3_2_3 (h : Lim u a) (g : Lim (u+v) b) : Lim v (b-a) := by simpa using g.sub h
-- 79:52-53 RecoverLimitFactor
theorem exercise_3_2_4 (h : Lim u a) (g : Lim (u*v) b) (e : a ≠ 0) : Lim v (b/a) := by
  apply (g.div h e).congr'
  filter_upwards [h.eventually (eventually_ne_nhds e)] with n hn
  exact mul_div_cancel_left₀ _ hn
-- 79:55-63 PowersOfTwoEscape
theorem exercise_3_2_5_a : p066_l32 (fun n => 2^n) := escapes (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
-- 79:55-63 SignedSquaresEscape
theorem exercise_3_2_5_b : p066_l32 (fun n => (-1)^n*(n:ℝ)^2) := by
  rintro ⟨x,h⟩
  have t : Lim (fun n => (n:ℝ)^2) |x| := by simpa [abs_mul,abs_pow] using h.abs
  exact example_3_2_8_a ⟨_,by simpa [Real.sqrt_sq (Nat.cast_nonneg _)] using t.sqrt⟩

-- 79:64-66 ShiftedSquareLimit
theorem exercise_3_2_6_a : Lim (fun n => (2+1/(n:ℝ))^2) 4 := by
  convert ((example_3_1_6_a.const_add 2).pow 2) using 2; norm_num
-- 79:65-66 AlternatingShiftedReciprocal
theorem exercise_3_2_6_b : Lim (fun n => (-1)^n/((n:ℝ)+2)) 0 := by
  apply smallError example_3_1_6_a
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [sub_zero,abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_pos (by positivity : 0 < (n:ℝ)+2)]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)
-- 79:67-68 OppositeRootShifts
theorem exercise_3_2_6_c : Lim (fun n => (Real.sqrt n-1)/(Real.sqrt n+1)) 1 := by
  have t := ((tendsto_const_nhds (x := (1:ℝ))).sub invRoot).div (invRoot.const_add 1)
    (by norm_num : (1:ℝ)+0 ≠ 0)
  norm_num at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Pi.div_apply]
  field_simp <;> ring
-- 79:67-68 SuccessorOverRootProduct
theorem exercise_3_2_6_d : Lim (fun n => ((n:ℝ)+1)/(n*Real.sqrt n)) 0 := by
  have t := (example_3_1_6_a.const_add 1).mul invRoot
  rw [mul_zero] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn; field_simp
-- 79:70-71 BoundedTimesNull
theorem exercise_3_2_7 (h : Lim u 0) (g : definition_3_2_1 v) : Lim (u*v) 0 := by
  obtain ⟨M,_,p⟩ := g
  apply smallError (v := fun n => |u n| * M) (by simpa using h.abs.mul_const M)
  filter_upwards [eventually_ge_atTop 1] with n hn
  simpa [abs_mul] using mul_le_mul_of_nonneg_left (p n hn) (abs_nonneg (u n))
-- 79:73-74 VaryingExponent
theorem exercise_3_2_8 : Lim (fun n => (1+1/(n:ℝ))^n) (Real.exp 1) ∧ Real.exp 1 ≠ 1 :=
  ⟨Real.tendsto_one_add_div_pow_exp 1,ne_of_gt (Real.one_lt_exp_iff.mpr one_pos)⟩

-- 79:76-76 ConsecutiveRootLimits
theorem exercise_3_2_9 : let y : SeqR := fun n => Real.sqrt (n+1)-Real.sqrt n
    Lim y 0 ∧ Lim (fun n => Real.sqrt n*y n) (1/2) := by
  intro y
  have t : Lim (fun n => 1/(Real.sqrt (1+1/(n:ℝ))+1)) (1/2) := by
    convert (tendsto_const_nhds (x := (1:ℝ))).div ((example_3_1_6_a.const_add 1).sqrt.add_const 1)
      (by positivity) using 2 <;> norm_num [Real.sqrt_one]
  have g : Lim (fun n => Real.sqrt n*y n) (1/2) := by
    apply t.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold y
    rw [show 1+1/(n:ℝ) = (n+1)/n by field_simp,Real.sqrt_div (by positivity)]
    field_simp
    nlinarith [Real.sq_sqrt (by positivity : (0:ℝ) ≤ n+1),Real.sq_sqrt (Nat.cast_nonneg n)]
  refine ⟨?_,g⟩
  have k := invRoot.mul g
  rw [zero_mul] at k
  apply k.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn; field_simp

-- 79:78-81 ScaledRootOfRoot
theorem exercise_3_2_10_a : Lim (fun n => (3*Real.sqrt n)^(1/(2*(n:ℝ)))) 1 := by
  have t := ((example_3_1_11_c (by norm_num : (0:ℝ) < 3)).mul example_3_1_11_d.sqrt).sqrt
  simp only [Real.sqrt_one,mul_one] at t
  apply t.congr'
  filter_upwards with n
  simp only [Real.sqrt_eq_rpow]
  rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 3) _) (by positivity),
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (by positivity)]
  simp only [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 3), ← Real.rpow_mul (Nat.cast_nonneg n)]
  ring_nf
-- 79:78-81 LogarithmicExponent
theorem exercise_3_2_10_b : Lim (fun n => ((n:ℝ)+1)^(1/Real.log (n+1))) (Real.exp 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h := Real.log_pos (by simp [hn] : 1 < (n:ℝ)+1)
  rw [Real.rpow_def_of_pos (by positivity),mul_one_div_cancel h.ne']

-- 79:83-84 RatioOfPowerSums
theorem exercise_3_2_11 (h : 0 < a) (g : a < b) :
    Lim (fun n => (a^(n+1)+b^(n+1))/(a^n+b^n)) b := by
  have p := h.trans g
  have t := example_3_1_11_b (div_pos h p) ((div_lt_one p).mpr g)
  have l := ((t.const_mul a).add_const b).div (t.add_const 1) (by norm_num : (0:ℝ)+1 ≠ 0)
  simp only [mul_zero,zero_add,div_one] at l
  apply l.congr'
  filter_upwards with n
  simp only [Pi.div_apply]
  rw [div_pow,pow_succ a,pow_succ b]
  field_simp

-- 79:86-86 RootProductCorrection
theorem exercise_3_2_12 (ha : 0 < a) (hb : 0 < b) :
    Lim (fun n => Real.sqrt ((n+a)*(n+b))-(n:ℝ)) ((a+b)/2) := by
  have t := ((exercise_3_1_4 (a*b)).const_add (a+b)).div
    ((((exercise_3_1_4 a).const_add 1).mul ((exercise_3_1_4 b).const_add 1)).sqrt.add_const 1)
    (by positivity)
  norm_num at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Pi.div_apply]
  rw [show (1+a/(n:ℝ))*(1+b/n) = ((n+a)*(n+b))/n^2 by field_simp,
    Real.sqrt_div (by positivity),Real.sqrt_sq (Nat.cast_nonneg n)]
  field_simp
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ (n+a)*(n+b) by positivity)]

theorem rootSqueeze (u : SeqR) (h : ∀ n ≥ 1, 1 ≤ u n ∧ u n ≤ (n:ℝ)^n) :
    Lim (fun n => u n^(1/(n:ℝ)^2)) 1 := by
  refine theorem_3_2_7 (u := fun _ => 1) tendsto_const_nhds example_3_1_11_d fun n hn => ?_
  refine ⟨Real.one_le_rpow (h n hn).1 (by positivity),?_⟩
  have t := Real.rpow_le_rpow (zero_le_one.trans (h n hn).1) (h n hn).2
    (show (0:ℝ) ≤ 1/(n:ℝ)^2 by positivity)
  rwa [← Real.rpow_natCast_mul (Nat.cast_nonneg n),show (n:ℝ)*(1/n^2) = 1/n by field_simp] at t
-- 79:88-91 IndexSquareRootSqueeze
theorem exercise_3_2_13_a : Lim (fun n => (n:ℝ)^(1/(n:ℝ)^2)) 1 := by
  refine rootSqueeze (fun n => n) fun n hn => ?_
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨h,by simpa using pow_le_pow_right₀ h hn⟩
-- 79:88-91 FactorialRootSqueeze
theorem exercise_3_2_13_b : Lim (fun n => (n.factorial:ℝ)^(1/(n:ℝ)^2)) 1 :=
  rootSqueeze _ fun n _ => ⟨by exact_mod_cast Nat.factorial_pos n,by exact_mod_cast Nat.factorial_le_pow n⟩
-- 79:92-92 RootOfTwoPowers
theorem exercise_3_2_14 (ha : 0 < a) (hab : a < b) :
    Lim (fun n => (a^n+b^n)^(1/(n:ℝ))) b := by
  have hb := ha.trans hab
  refine theorem_3_2_7 (u := fun _ => b) (w := fun n => 2^(1/(n:ℝ))*b)
    tendsto_const_nhds (by simpa using (example_3_1_11_c (by norm_num : (0:ℝ) < 2)).mul_const b)
    fun n hn => ?_
  have e : (b^n)^(1/(n:ℝ)) = b := by rw [one_div,Real.pow_rpow_inv_natCast hb.le (by omega)]
  constructor
  · exact e.ge.trans (Real.rpow_le_rpow (by positivity) (by linarith [pow_pos ha n]) (by positivity))
  · have t := Real.rpow_le_rpow (by positivity : 0 ≤ a^n+b^n)
      (show a^n+b^n ≤ 2*b^n by linarith [pow_le_pow_left₀ ha.le hab.le n])
      (show 0 ≤ 1/(n:ℝ) by positivity)
    rwa [Real.mul_rpow (by positivity) (by positivity),e] at t

abbrev SuccessorFraction := @exercise_3_2_1_a
abbrev SignedSuccessorFraction := @exercise_3_2_1_b
abbrev HalfIndexLowerBound := @hint_3_2_1_c
abbrev SquareOverSuccessor := @exercise_3_2_1_c
abbrev TwiceSquarePlusThree := @exercise_3_2_1_d
abbrev DivergentSummands := @exercise_3_2_2_a
abbrev DivergentFactors := @exercise_3_2_2_b
abbrev RecoverSummand := @exercise_3_2_3
abbrev RecoverLimitFactor := @exercise_3_2_4
abbrev PowersOfTwoEscape := @exercise_3_2_5_a
abbrev SignedSquaresEscape := @exercise_3_2_5_b
abbrev ShiftedSquareLimit := @exercise_3_2_6_a
abbrev AlternatingShiftedReciprocal := @exercise_3_2_6_b
abbrev OppositeRootShifts := @exercise_3_2_6_c
abbrev SuccessorOverRootProduct := @exercise_3_2_6_d
abbrev BoundedTimesNull := @exercise_3_2_7
abbrev VaryingExponent := @exercise_3_2_8
abbrev ConsecutiveRootLimits := @exercise_3_2_9
abbrev ScaledRootOfRoot := @exercise_3_2_10_a
abbrev LogarithmicExponent := @exercise_3_2_10_b
abbrev RatioOfPowerSums := @exercise_3_2_11
abbrev RootProductCorrection := @exercise_3_2_12
abbrev IndexSquareRootSqueeze := @exercise_3_2_13_a
abbrev FactorialRootSqueeze := @exercise_3_2_13_b
abbrev RootOfTwoPowers := @exercise_3_2_14

end
end Bartle.RealAnalysis.Chapter03
