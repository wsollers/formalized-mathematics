import OSearcoid.MetricSpaces.Chapter10.FixedPoints
import Mathlib.Data.Complex.BigOperators

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter10
open Function Real Set

private def cosinePolynomial (x : ℝ) :=
  ∑ n ∈ Finset.range 20, x^n / n.factorial * (Complex.I ^ (n % 4)).re

private theorem truncationError {x : ℝ} (small : |x| ≤ 1) :
    |cos x - cosinePolynomial x| ≤ 0.000000000000000001 := by
  let z := (x : ℂ) * Complex.I
  have smallNorm : ‖z‖ ≤ 1 := by simpa [z,norm_mul] using small
  have projection : (∑ n ∈ Finset.range 20, z^n / n.factorial).re = cosinePolynomial x := by
    rw [Complex.re_sum,cosinePolynomial]
    apply Finset.sum_congr rfl
    intro n _
    have factor : z^n / n.factorial = ((x^n / n.factorial : ℝ) : ℂ) * Complex.I ^ n := by
      rw [Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,div_mul_eq_mul_div]
      exact congrArg (· / (n.factorial : ℂ)) (mul_pow _ _ _)
    rw [factor,Complex.re_ofReal_mul,Complex.I_pow_eq_pow_mod n]
  have remainder := (Complex.abs_re_le_norm _).trans
    (Complex.exp_bound smallNorm (by decide : 0 < 20))
  rw [Complex.sub_re,projection,show (Complex.exp z).re = cos x from
    Complex.exp_ofReal_mul_I_re x] at remainder
  refine remainder.trans ((mul_le_mul_of_nonneg_right
    (pow_le_one₀ (norm_nonneg _) smallNorm) (by positivity)).trans ?_)
  norm_num [Nat.factorial]

private theorem roundedStep {x a b r : ℝ} (input : |x-a| ≤ r) (small : |a| ≤ 1)
    (rounded : |cosinePolynomial a - b| ≤ 0.000000000000000009) :
    |cos x - b| ≤ r + 0.00000000000000001 := by
  have changeBound := (abs_cos_sub_cos_le x a).trans input
  linarith [truncationError small,abs_sub_le (cos x) (cos a) b,
    abs_sub_le (cos a) (cosinePolynomial a) b]

theorem p198_l34 :
    |cos^[2] 0 - 0.54030230586814| < 0.000000000000005 ∧
    |cos^[3] 0 - 0.85755321584639| < 0.000000000000005 ∧
    |cos^[4] 0 - 0.65428979049778| < 0.000000000000005 ∧
    |cos^[5] 0 - 0.79348035874257| < 0.000000000000005 := by
  have first : |cos^[1] 0 - 1| ≤ 0 := by simp
  have second := roundedStep first (b := 0.54030230586813972) (by norm_num)
    (by norm_num [cosinePolynomial,Finset.sum_range_succ,Nat.factorial])
  have third := roundedStep second (b := 0.85755321584639341) (by norm_num)
    (by norm_num [cosinePolynomial,Finset.sum_range_succ,Nat.factorial])
  have fourth := roundedStep third (b := 0.65428979049777915) (by norm_num)
    (by norm_num [cosinePolynomial,Finset.sum_range_succ,Nat.factorial])
  have fifth := roundedStep fourth (b := 0.79348035874256559) (by norm_num)
    (by norm_num [cosinePolynomial,Finset.sum_range_succ,Nat.factorial])
  simp only [iterate_succ_apply',iterate_zero_apply,abs_lt] at *
  rw [abs_le] at second third fourth fifth
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
abbrev FourEarlyCosineIteratesRoundToFourteenDecimalPlaces := p198_l34

theorem p198_l36 {z : ℝ} (fixed : cos z = z) :
    |z - 0.73908513321516| < 0.000000000000005 := by
  let center : ℝ := 0.73908513321516
  have near : |cosinePolynomial center - center| < 0.000000000000002 := by
    norm_num [center,cosinePolynomial,Finset.sum_range_succ,Nat.factorial]
  have residual : |cos center - center| < 0.000000000000005 := by
    have truncation := truncationError (x := center) (by norm_num [center])
    exact (abs_sub_le (cos center) (cosinePolynomial center) center).trans_lt
      ((add_lt_add_of_le_of_lt truncation near).trans (by norm_num))
  obtain ⟨root,inside,_,unique,_⟩ := example_10_10_6.2
  have bounds : z ∈ Ioo 0 (π/2) := (unique z fixed).symm ▸ inside
  change |z - center| < _
  refine lt_of_le_of_lt ?_ residual
  rcases le_total z center with left | right
  · have comparison := cos_le_cos_of_nonneg_of_le_pi bounds.1.le
      (show center ≤ π by unfold center; linarith [two_le_pi]) left
    rw [fixed] at comparison
    rw [abs_sub_comm z center, abs_sub_comm (cos center) center,
      abs_of_nonneg (sub_nonneg.mpr left)]
    exact (sub_le_sub_left comparison center).trans (le_abs_self _)
  have comparison := cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ center by norm_num [center])
    (show z ≤ π by linarith [bounds.2,pi_pos]) right
  rw [fixed] at comparison
  rw [abs_of_nonneg (sub_nonneg.mpr right)]
  exact (sub_le_sub_right comparison center).trans (le_abs_self _)
abbrev TheCosineFixedPointRoundsToFourteenDecimalPlaces := @p198_l36

end OSearcoid.MetricSpaces.Chapter10
