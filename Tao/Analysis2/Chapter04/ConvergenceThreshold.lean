import Tao.Analysis2.Chapter04.OrderedPowerSeries

/-! Recovering the radius from the convergence set (PDF 81).
Theorem 4.1.6(a,b) leaves the boundary itself unrestricted. -/

namespace Tao.Analysis2.Chapter04

open Chapter03
open scoped ENNReal

theorem p081_l15 (a : ℝ) (c : ℕ → ℝ) (R : ℝ≥0∞)
    (inside : ∀ x, ENNReal.ofReal |x-a| < R → NumericalSeriesConverges (terms a c x))
    (outside : ∀ x, R < ENNReal.ofReal |x-a| → ¬ NumericalSeriesConverges (terms a c x)) :
    Radius c = R := by
  rcases lt_trichotomy (Radius c) R with smaller | equal | larger
  · obtain ⟨r, nonnegative, above, below⟩ := ENNReal.lt_iff_exists_real_btwn.mp smaller
    have distance : |a+r-a| = r := by rw [add_sub_cancel_left, abs_of_nonneg nonnegative]
    have converges := inside (a+r) (by rwa [distance])
    exact (theorem_4_1_6_a (a := a) (x := a+r) (c := c) (by rwa [distance]) converges).elim
  · exact equal
  · obtain ⟨r, nonnegative, above, below⟩ := ENNReal.lt_iff_exists_real_btwn.mp larger
    have distance : |a+r-a| = r := by rw [add_sub_cancel_left, abs_of_nonneg nonnegative]
    have diverges := outside (a+r) (by rwa [distance])
    exact (diverges (numericalConvergenceOfAbsolute (theorem_4_1_6_b (by rwa [distance])))).elim

abbrev RecoverRadiusFromConvergence := p081_l15

end Tao.Analysis2.Chapter04
