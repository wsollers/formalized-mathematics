import Zorich.MathematicalAnalysis1.Chapter02.Line

namespace Zorich.MathematicalAnalysis1.Chapter02
noncomputable section

-- 80:8-15 definition MeasurementErrors | Absolute error and optional relative error, divided by the measured magnitude.
def definition_2_2_9 (x a : ℝ) : ℝ × Option ℝ :=
  (|x-a|, if a = 0 then none else some (|x-a|/|a|))

-- 80:16-22 claim ErrorInterval | The plus-minus convention includes both endpoints.
theorem p080_l22 (x a d : ℝ) : |x-a| ≤ d ↔ a-d ≤ x ∧ x ≤ a+d := by
  rw [abs_le]; constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

def reading (a d r p : ℝ) : Prop := 0 < a ∧ d/a ≤ r ∧ 100*r = p ∧
  ∀ x, |x-a| ≤ d → |x-a|/|a| ≤ r

private lemma scaleReading {a d r p s : ℝ} (h : 0 < a) (k : d/a ≤ r)
    (e : 100*r = p) (hs : 0 < s) : reading (a*s) (d*s) r p := by
  have u : d*s/(a*s) ≤ r := by rw [mul_div_mul_right _ _ hs.ne']; exact k
  refine ⟨mul_pos h hs,u,e,fun x hx => ?_⟩
  rw [abs_of_pos (mul_pos h hs)]
  exact (div_le_div_of_nonneg_right hx (mul_pos h hs).le).trans u

-- 80:23-46 example PhysicalReadings | SI scales, relative and percent ceilings for G, light speed, electron charge and mass.
theorem p080_l23 :
    reading (6.672598*10^(-11 : ℤ)) (0.00085*10^(-11 : ℤ)) 0.00013 0.013 ∧
    reading 299792458 0 0 0 ∧
    reading (1.60217733*10^(-19 : ℤ)) (0.00000049*10^(-19 : ℤ)) 0.00000031 0.000031 ∧
    reading (9.1093897*10^(-31 : ℤ)) (0.0000054*10^(-31 : ℤ)) 0.0000006 0.00006 := by
  have c := scaleReading (a := 299792458) (d := 0) (r := 0) (p := 0) (s := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨scaleReading ?_ ?_ ?_ ?_, by simpa using c,
    scaleReading ?_ ?_ ?_ ?_,scaleReading ?_ ?_ ?_ ?_⟩ <;> norm_num

-- 80:28-46 counterexample PlanckEndpoint | At the upper endpoint the Planck error exceeds the six-unit relative bound.
theorem p080_l38_obstruction :
    let a : ℝ := 6.6260755*10^(-34 : ℤ)
    let d : ℝ := 0.0000040*10^(-34 : ℤ)
    |(a+d)-a| ≤ d ∧ 0.0000006 < |(a+d)-a|/|a| ∧ 0.00006 < 100*(|(a+d)-a|/|a|) := by
  norm_num

-- 80:28-46 example PlanckReading | Round the upper limit outward to 6.04 times ten to minus seven.
theorem p080_l38_corrected :
    reading (6.6260755*10^(-34 : ℤ)) (0.000004*10^(-34 : ℤ)) 0.000000604 0.0000604 :=
  scaleReading (by norm_num) (by norm_num) (by norm_num) (by norm_num)

variable (x y a b : ℝ)

-- 80:49-81:8 proposition AbsoluteSum | (2.1) add the two absolute errors.
theorem formula_2_1 : |x+y-(a+b)| ≤ |x-a|+|y-b| := by
  rw [show x+y-(a+b) = x-a+(y-b) by ring]
  exact abs_add_le _ _

-- 81:9-10 proposition AbsoluteProduct | (2.2) retain the mixed second-order term.
theorem formula_2_2 : |x*y-a*b| ≤ |a| * |y-b| + |b| * |x-a| + |x-a| * |y-b| := by
  rw [show x*y-a*b = (a*(y-b)+b*(x-a))+(x-a)*(y-b) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (x-a)]
  exact add_le_add (by simpa only [abs_mul] using abs_add_le (a*(y-b)) (b*(x-a))) le_rfl

-- 81:11-79 proposition AbsoluteQuotient | (2.3) use the reverse triangle inequality for the true divisor.
theorem formula_2_3 (hy : y ≠ 0) (hb : b ≠ 0) (h : |y-b|/|b| < 1) :
    |x/y-a/b| ≤ (|a| * |y-b|+|b| * |x-a|)/b^2 * (1/(1-|y-b|/|b|)) := by
  have p := abs_pos.mpr hb
  have q : 0 < |b|-|y-b| := sub_pos.mpr ((div_lt_one p).mp h)
  have k : |b|-|y-b| ≤ |y| := by
    have t := abs_sub_le b y 0
    rw [sub_zero,sub_zero,abs_sub_comm b] at t
    linarith
  rw [div_sub_div _ _ hy hb,abs_div,abs_mul, ← sq_abs b]
  calc
    _ ≤ (|a| * |y-b|+|b| * |x-a|)/((|b|-|y-b|)*|b|) := by
      refine div_le_div₀ (by positivity) ?_ (mul_pos q p) (mul_le_mul_of_nonneg_right k p.le)
      rw [show x*b-y*a = -(a*(y-b))+b*(x-a) by ring]
      simpa only [abs_neg,abs_mul] using abs_add_le (-(a*(y-b))) (b*(x-a))
    _ = _ := by
      rw [one_sub_div p.ne']
      field_simp

-- 81:80-85 corollary RelativeSum | (2.1′) only at a nonzero approximate sum.
theorem formula_2_1_prime (h : a+b ≠ 0) :
    |x+y-(a+b)|/|a+b| ≤ (|x-a|+|y-b|)/|a+b| :=
  div_le_div_of_nonneg_right (formula_2_1 x y a b) (abs_pos.mpr h).le

-- 81:86-87 counterexample RelativeProductTypo | Relative errors one and one half refute the repeated second error.
theorem formula_2_2_prime_obstruction :
    |(2 : ℝ)*1.5-1*1|/|1*1| > |2-1|/|1| + |1.5-1|/|1| + (|1.5-1|/|1|)^2 := by norm_num

-- 81:86-87 corollary RelativeProduct | (2.2′) use the product of the two relative errors.
theorem formula_2_2_prime_corrected (ha : a ≠ 0) (hb : b ≠ 0) :
    |x*y-a*b|/|a*b| ≤ |x-a|/|a| + |y-b|/|b| + (|x-a|/|a|)*(|y-b|/|b|) := by
  refine (div_le_div_of_nonneg_right (formula_2_2 x y a b) (abs_nonneg (a*b))).trans_eq ?_
  rw [abs_mul]
  have := abs_pos.mpr ha
  have := abs_pos.mpr hb
  field_simp
  <;> ring

-- 81:88-96 corollary RelativeQuotient | (2.3′) denominator correction with nonzero approximate quotient.
theorem formula_2_3_prime (ha : a ≠ 0) (hy : y ≠ 0) (hb : b ≠ 0) (h : |y-b|/|b| < 1) :
    |x/y-a/b|/|a/b| ≤ (|x-a|/|a|+|y-b|/|b|)/(1-|y-b|/|b|) := by
  refine (div_le_div_of_nonneg_right (formula_2_3 x y a b hy hb h) (abs_nonneg (a/b))).trans_eq ?_
  rw [abs_div,← sq_abs b]
  have p := abs_pos.mpr ha
  have q := abs_pos.mpr hb
  have r := sub_pos.mpr h
  field_simp
  <;> ring

-- 81:97-82:20 counterexample LinearizedErrors | With both approximations one, even one-percent changes defeat all four simplified estimates.
theorem p081_l97 :
    |(1.01 : ℝ)*1.01-1| > 0.01+0.01 ∧ |(1.01 : ℝ)/0.99-1| > (0.01+0.01)/1^2 ∧
    |(1.01 : ℝ)*1.01-1|/1 > 0.02 ∧ |(1.01 : ℝ)/0.99-1|/1 > 0.02 := by norm_num

-- 82:21-26 example CatastrophicCancellation | A small denominator or a nearly cancelled sum amplifies fixed errors without bound.
theorem p082_l21 (M : ℝ) (h : 1 < M) :
    1/(1/M) = M ∧ 1/(1-(1-1/M)) = M ∧ 1/(1+(-1+1/M)) = M := by
  simp [show (1 : ℝ)+(-1+1/M) = 1/M by ring]

-- 82:27-35 example DifferenceMeasurement | A single sheet measured by subtraction can be as thick as 0.8 cm within the readings.
theorem p082_l27 (h : |x-200| ≤ 0.5) (k : |y-199.8| ≤ 0.5) :
    y-x ≤ 0.8 ∧ |(199.5 : ℝ)-200| ≤ 0.5 ∧ |(200.3 : ℝ)-199.8| ≤ 0.5 ∧
    (200.3 : ℝ)-199.5 = 0.8 := by
  rw [abs_le] at h k
  exact ⟨by linarith,by norm_num,by norm_num,by norm_num⟩

-- 82:36-43 example StackMeasurement | A thousand sheets: cm, mm, relative and percent bounds.
theorem p082_l36 (h : |x-20| ≤ 0.5) :
    |x/1000-0.02| ≤ 0.0005 ∧ |x/100-0.2| ≤ 0.005 ∧
    |x/100-0.2|/0.2 ≤ 0.025 ∧ 100*(|x/100-0.2|/0.2) ≤ 2.5 := by
  rw [abs_le] at h
  have k : |x/100-0.2| ≤ 0.005 := by rw [abs_le]; constructor <;> linarith
  exact ⟨by rw [abs_le]; constructor <;> linarith,k,by norm_num1 at *; linarith,by norm_num1 at *; linarith⟩

abbrev MeasurementErrors := @definition_2_2_9
abbrev ErrorInterval := @p080_l22
abbrev PhysicalReadings := @p080_l23
abbrev PlanckEndpoint := @p080_l38_obstruction
abbrev PlanckReading := @p080_l38_corrected
abbrev AbsoluteSum := @formula_2_1
abbrev AbsoluteProduct := @formula_2_2
abbrev AbsoluteQuotient := @formula_2_3
abbrev RelativeSum := @formula_2_1_prime
abbrev RelativeProductTypo := @formula_2_2_prime_obstruction
abbrev RelativeProduct := @formula_2_2_prime_corrected
abbrev RelativeQuotient := @formula_2_3_prime
abbrev LinearizedErrors := @p081_l97
abbrev CatastrophicCancellation := @p082_l21
abbrev DifferenceMeasurement := @p082_l27
abbrev StackMeasurement := @p082_l36

end
end Zorich.MathematicalAnalysis1.Chapter02
