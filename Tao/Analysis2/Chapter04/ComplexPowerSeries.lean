import Tao.Analysis2.Chapter04.ComplexConvergence

/-! PDF 100. Convergence at any point supplies a geometric
majorant on every strictly smaller disk. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open scoped ENNReal

variable {c : ℕ → ℂ} {a z : ℂ}

theorem p100_l53_outside (h : Radius (coefficientNorms c) < ENNReal.ofReal ‖z-a‖) :
    ¬ ∃ L, complexSumsTo (complexPowerTerms a c z) L := by
  rintro ⟨L, converges⟩
  obtain ⟨r, nonnegative, outside, closer⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  have distance := (ENNReal.ofReal_lt_ofReal_iff'.mp closer).1
  have positive := nonnegative.trans_lt distance
  have ratio := div_nonneg nonnegative positive.le
  have small : r / ‖z-a‖ < 1 := (div_lt_one positive).mpr distance
  obtain ⟨M, upper⟩ := (complexTermsNull converges).bddAbove_range
  have bound (n : ℕ) : ‖complexPowerTerms a c z n‖ ≤ M := upper ⟨n, rfl⟩
  have geometric := (summable_geometric_of_lt_one ratio small).mul_left M
  have comparison (n : ℕ) : ‖terms 0 (coefficientNorms c) r n‖ ≤ M * (r / ‖z-a‖)^n := by
    have estimate := mul_le_mul_of_nonneg_right (bound n) (pow_nonneg ratio n)
    rw [normPowerTerms] at estimate
    apply le_trans _ estimate
    simp only [Real.norm_eq_abs, terms, PowerTerm, definition_4_1_1, coefficientNorms,
      sub_zero, abs_mul, abs_norm, abs_pow, abs_of_nonneg nonnegative, div_pow]
    have nonzero : ‖z-a‖^n ≠ 0 := pow_ne_zero _ positive.ne'
    exact le_of_eq (by field_simp)
  have realSeries := Summable.of_norm_bounded geometric comparison
  exact theorem_4_1_6_a (a := 0) (c := coefficientNorms c) (x := r)
    (by rwa [sub_zero, abs_of_nonneg nonnegative]) ⟨_, realSeries.hasSum.tendsto_sum_nat⟩

abbrev ComplexDivergenceOutsideRadius := @p100_l53_outside

end

end Tao.Analysis2.Chapter04
