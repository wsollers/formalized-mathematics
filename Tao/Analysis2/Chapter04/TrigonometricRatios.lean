import Tao.Analysis2.Chapter04.ExponentialTerms

/-! PDF 103. The ratio test for both real trigonometric series.
Use the even and odd degrees of the exponential series separately. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Filter Topology Chapter03

/-- For either parity, a step from one term to the next advances the
exponential series by two degrees. Multiply the two adjacent ratios. -/
private lemma paritySeriesAbsolute (x : ℝ) (k : ℕ) :
    AbsolutelyConvergentNumericalSeries
      (fun n : ℕ => (-1 : ℝ)^n * x^(2*n+k) / (2*n+k).factorial) := by
  by_cases zero : x = 0
  · subst x
    apply convergenceFromTail 1
    have positive (i : ℕ) : 2 * (1+i) + k ≠ 0 := by omega
    refine ⟨0, ?_⟩
    simp [zero_pow (positive _)]
  let degree (n : ℕ) := 2*n+k
  have unbounded : Tendsto degree atTop atTop := by
    apply tendsto_atTop_mono (f := id) _ tendsto_id
    intro n
    change n ≤ 2*n+k
    omega
  have ratios := exercise_4_5_1_ratio zero
  have first := ratios.comp unbounded
  have second := ratios.comp ((tendsto_add_atTop_nat 1).comp unbounded)
  have product := second.mul first
  rw [mul_zero] at product
  refine ratioTestConvergence (fun n => ?_) ?_ zero_lt_one
  · exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ zero))
      (by positivity)
  apply product.congr
  intro n
  have middle : |expTerms x (degree n + 1)| ≠ 0 :=
    abs_ne_zero.mpr (div_ne_zero (pow_ne_zero _ zero) (by positivity))
  have advance : degree n + 1 + 1 = 2*(n+1)+k := by unfold degree; omega
  simp only [Function.comp_apply, absoluteRatios, advance]
  rw [div_mul_div_cancel₀ middle]
  simp [expTerms, degree, abs_div, abs_mul, abs_pow]

theorem p103_l03_absolute (x : ℝ) :
    AbsolutelyConvergentNumericalSeries
        (fun n : ℕ => (-1 : ℝ)^n * x^(2*n) / (2*n).factorial) ∧
      AbsolutelyConvergentNumericalSeries
        (fun n : ℕ => (-1 : ℝ)^n * x^(2*n+1) / (2*n+1).factorial) :=
  ⟨paritySeriesAbsolute x 0, paritySeriesAbsolute x 1⟩

abbrev AbsoluteRealTrigonometricSeries := p103_l03_absolute

end

end Tao.Analysis2.Chapter04
