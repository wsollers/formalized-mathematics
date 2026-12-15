import Bartle.RealAnalysis.Chapter07.ConvexRules

namespace Bartle.RealAnalysis.Chapter07
noncomputable section
open Chapter06 Set Real MeasureTheory

abbrev bell (x : ℝ) := exp (-(x^2))
abbrev bellJet : Jet
  | 0 => bell
  | 1 => fun x => bell x*(-2*x)
  | 2 => fun x => 2*bell x*(2*x^2-1)
  | 3 => fun x => bell x*(12*x-8*x^3)
  | _ => fun x => 4*bell x*(4*x^4-12*x^2+3)

theorem bellSmooth : Smooth bellJet 4 0 1 := by
  refine ⟨fun k h x _ => ?_,by simp [bellJet,bell]; fun_prop⟩
  have D : HasDerivAt bell (bell x*(-2*x)) x := by
    convert (p170_l55 x).neg.exp using 1 <;> first | rfl | (simp [bell,Pi.neg_apply] <;> ring)
  apply HasDerivAt.hasDerivWithinAt
  interval_cases k
  · exact D
  · convert D.mul ((hasDerivAt_id' x).const_mul (-2)) using 1 <;> first | rfl | (norm_num [bellJet,Pi.mul_apply] <;> ring)
  · convert (D.const_mul 2).mul (((p170_l55 x).const_mul 2).sub_const 1) using 1 <;> first | rfl | (norm_num [bellJet,Pi.mul_apply] <;> ring)
  convert D.mul (((hasDerivAt_id' x).const_mul 12).sub ((hasDerivAt_pow 3 x).const_mul 8)) using 1 <;> first | rfl | (norm_num [bellJet,Pi.mul_apply] <;> ring)

theorem bellBounds (x : ℝ) (i : x ∈ Icc (0:ℝ) 1) :
    exp (-x) ≤ bell x ∧ bell x ≤ 1 ∧ |bellJet 2 x| ≤ 2 ∧ |bellJet 4 x| ≤ 20 := by
  have p := exp_pos (-(x^2))
  have q : bell x ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have A : x^2 ≤ 1 := by nlinarith [i.1,i.2]
  refine ⟨exp_le_exp.mpr (by nlinarith [i.1,i.2]),q,?_,?_⟩
  · simp only [bellJet,abs_mul,abs_of_pos p,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have h : |2*x^2-1| ≤ 1 := abs_le.mpr ⟨by nlinarith,by linarith⟩
    unfold bell at *; nlinarith [abs_nonneg (2*x^2-1)]
  have h : |4*x^4-12*x^2+3| ≤ 5 := abs_le.mpr ⟨by nlinarith [sq_nonneg (x^2-1)],
    by nlinarith [sq_nonneg x]⟩
  change |4*bell x*(4*x^4-12*x^2+3)| ≤ 20
  rw [abs_mul,abs_of_pos (mul_pos (by norm_num) p : 0 < 4*bell x)]
  unfold bell at *; nlinarith [abs_nonneg (4*x^4-12*x^2+3)]

theorem p231_l42 :
    1-1/exp 1 ≤ J bell 0 1 ∧ J bell 0 1 ≤ 1 ∧
    |1-1/(2*exp 1)-0.816| < 0.0005 ∧ 1/(2*exp 1) < 0.184 := by
  have L := noExceptions zero_lt_one (F := fun x => -exp (-x))
    (f := fun x => exp (-x)) (by fun_prop)
    (fun x _ => by simpa [Pi.neg_def] using ((hasDerivAt_id' x).neg.exp.neg).hasDerivWithinAt (s := Icc 0 1))
  have B := value zero_lt_one (theorem_7_2_6 zero_lt_one (smoothZero bellSmooth))
  have p : 0 < 2*exp 1 := by positivity
  have e : 0.1835 < 1/(2*exp 1) := (lt_div_iff₀ p).mpr (by linarith [exp_one_lt_d9])
  have d : 1/(2*exp 1) < 0.184 := (div_lt_iff₀ p).mpr (by linarith [exp_one_gt_d9])
  refine ⟨?_,?_,by rw [abs_lt]; constructor <;> linarith,d⟩
  · have h := theorem_7_1_4_c zero_lt_one L B (fun x i => (bellBounds x i).1)
    simp [exp_neg,bellJet] at h; rw [one_div]; linarith
  simpa [bellJet] using theorem_7_1_4_c zero_lt_one B (example_7_1_3_a 1 0 1)
    (fun x i => (bellBounds x i).2.1)

theorem p231_l52 (y : ℝ) (i : y ∈ Icc (0:ℝ) 1) :
    ∃ c ∈ Icc (0:ℝ) 1, exp (-y) = 1-y+y^2/2-y^3/6+y^4*exp (-c)/24 ∧
      0 ≤ y^4*exp (-c)/24 ∧ y^4*exp (-c)/24 ≤ y^4/24 := by
  rcases i.1.eq_or_lt with h|h
  · exact ⟨0,by norm_num,by simp [← h]⟩
  let D : Jet := fun k x => (-1:ℝ)^k*exp (-x)
  have H : SmoothSegment D 3 0 1 := by
    refine ⟨fun _ _ => by unfold D; fun_prop,fun k _ x _ => ?_⟩
    convert ((hasDerivAt_id' x).neg.exp.const_mul ((-1:ℝ)^k)) using 1 <;> try rfl
    unfold D; simp only [pow_succ,Pi.neg_apply]; ring
  obtain ⟨c,j,e⟩ := theorem_6_4_1_corrected H (left_mem_Icc.mpr zero_le_one) i h.ne
  rw [uIoo_of_lt h] at j
  refine ⟨c,⟨j.1.le,j.2.le.trans i.2⟩,?_,by positivity,?_⟩
  · norm_num [D,p196_l21,Finset.sum_range_succ,Nat.factorial] at e
    linarith
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity)
    (exp_le_one_iff.mpr (neg_nonpos.mpr j.1.le))) (by norm_num)

abbrev bellPolynomial (x : ℝ) := 1-x^2+x^4/2-x^6/6
theorem p232_l08 : HasR bellPolynomial 0 1 (26/35) := by
  have H := (theorem_7_1_4_b ((example_7_1_3_a 1 0 1).sub (exercise_7_3_2 zero_lt_one 2))
    (theorem_7_1_4_a (exercise_7_3_2 zero_lt_one 4) (1/2))).sub
      (theorem_7_1_4_a (exercise_7_3_2 zero_lt_one 6) (1/6))
  convert H.congr (g := bellPolynomial) (by intro x _; unfold bellPolynomial; ring) using 1; norm_num

theorem p232_l13 :
    J bell 0 1-26/35 ∈ Icc (0:ℝ) (1/216) ∧ |J bell 0 1-26/35| < 0.005 ∧
    |26/35-0.7429| < (0.00005:ℝ) ∧ |J bell 0 1-(1-1/(2*exp 1))| < 1/(2*exp 1) := by
  have H := (value zero_lt_one (theorem_7_2_6 zero_lt_one (show ContinuousOn bell (Icc 0 1) by
    unfold bell; fun_prop))).sub p232_l08
  have P (x : ℝ) (i : x ∈ Icc (0:ℝ) 1) : bell x-bellPolynomial x ∈ Icc (0:ℝ) (1/24*x^8) := by
    obtain ⟨c,_,e,p,q⟩ := p231_l52 (x^2) ⟨sq_nonneg _,by nlinarith [i.1,i.2]⟩
    unfold bell bellPolynomial; constructor <;> linarith
  have A := theorem_7_1_4_c zero_lt_one (example_7_1_3_a 0 0 1) H (fun _ i => (P _ i).1)
  have B := theorem_7_1_4_c zero_lt_one H
    (theorem_7_1_4_a (exercise_7_3_2 zero_lt_one 8) (1/24)) (fun _ i => (P _ i).2)
  norm_num at A B
  have u : 0.18 < 1/(2*exp 1) := (lt_div_iff₀ (by positivity)).mpr (by linarith [exp_one_lt_d9])
  exact ⟨⟨by linarith,by linarith⟩,by rw [abs_lt]; constructor <;> linarith,
    by norm_num,by rw [abs_lt]; constructor <;> linarith⟩

theorem example_7_4_2 : AntitoneOn bell (Icc 0 1) ∧
    |J bell 0 1-trap bell 0 1 8| ≤ (1-exp (-1))/16 ∧ (1-exp (-1))/16 < 0.04 ∧
    |J bell 0 1-trap bell 0 1 16| ≤ (1-exp (-1))/32 ∧ (1-exp (-1))/32 < 0.02 := by
  have H : AntitoneOn bell (Icc 0 1) := fun x i y _ h =>
    exp_le_exp.mpr (neg_le_neg (pow_le_pow_left₀ i.1 h 2))
  have t : 0.36 < exp (-1) := by
    rw [exp_neg,← one_div,lt_div_iff₀ (exp_pos _)]
    linarith [exp_one_lt_d9]
  have A := theorem_7_4_1 zero_lt_one (by decide : 0 < 8) (Or.inr H)
  have B := theorem_7_4_1 zero_lt_one (by decide : 0 < 16) (Or.inr H)
  have E : |bell 1-bell 0| = 1-exp (-1) := by
    rw [abs_of_nonpos (sub_nonpos.mpr (H (by simp) (by simp) zero_le_one))]; simp [bell]
  rw [E] at A B; norm_num at A B
  exact ⟨H,by linarith,by linarith,by linarith,by linarith⟩

theorem example_7_4_5 : Smooth bellJet 2 0 1 ∧ (∀ x ∈ Icc (0:ℝ) 1, |bellJet 2 x| ≤ 2) ∧
    |trap bell 0 1 8-J bell 0 1| ≤ 1/384 ∧ (1:ℝ)/384 < 0.003 ∧
    |trap bell 0 1 16-J bell 0 1| ≤ 1/1536 ∧ (1:ℝ)/1536 < 0.00066 := by
  have A : Smooth bellJet 2 0 1 := ⟨fun k j => bellSmooth.1 k (by omega),by
    simp [bellJet,bell]; fun_prop⟩
  have B := fun x i => (bellBounds x i).2.2.1
  refine ⟨A,B,?_,by norm_num,?_,by norm_num⟩
  · have h := corollary_7_4_4 zero_lt_one (by decide : 0 < 8) A B
    norm_num [bellJet] at h; exact h
  have h := corollary_7_4_4 zero_lt_one (by decide : 0 < 16) A B
  norm_num [bellJet] at h; exact h

theorem example_7_4_10_counterexample :
    Smooth (fun n x => 4*bellJet n x) 4 0 1 ∧
    4*bellJet 4 0 = 48 ∧ 20 < |4*bellJet 4 0| ∧ 4*bellJet 4 0 ≠ bellJet 4 0 :=
  ⟨⟨fun k j x i => (bellSmooth.1 k j x i).const_mul 4,continuousOn_const.mul bellSmooth.2⟩,
    by norm_num [bellJet,bell]⟩
theorem example_7_4_10_corrected :
    (∀ x ∈ Icc (0:ℝ) 1, |bellJet 4 x| ≤ 20) ∧
    |simpson bell 0 1 8-J bell 0 1| ≤ 1/36864 ∧ (1:ℝ)/36864 < 0.00003 ∧
    |simpson bell 0 1 16-J bell 0 1| ≤ 1/589824 ∧ (1:ℝ)/589824 < 0.0000017 := by
  have B := fun x i => (bellBounds x i).2.2.2
  refine ⟨B,?_,by norm_num,?_,by norm_num⟩
  · have h := corollary_7_4_9 zero_lt_one (by decide : 0 < 8) ⟨4,rfl⟩ bellSmooth B
    norm_num [bellJet] at h; exact h
  have h := corollary_7_4_9 zero_lt_one (by decide : 0 < 16) ⟨8,rfl⟩ bellSmooth B
  norm_num [bellJet] at h; exact h

abbrev GaussianPointwiseBounds := @bellBounds
abbrev GaussianElementaryBracket := @p231_l42
abbrev GaussianTaylor := @p231_l52
abbrev GaussianPolynomialIntegral := @p232_l08
abbrev GaussianApproximationErrors := @p232_l13
abbrev GaussianMonotoneRule := @example_7_4_2
abbrev GaussianCurvatureRule := @example_7_4_5
abbrev ScaledGaussianFailure := @example_7_4_10_counterexample
abbrev GaussianSimpsonRule := @example_7_4_10_corrected

end
end Bartle.RealAnalysis.Chapter07
