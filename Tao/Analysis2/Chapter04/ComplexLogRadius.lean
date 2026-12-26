import Tao.Analysis2.Chapter04.PositiveBasePowers
import Tao.Analysis2.Chapter04.LogarithmPowerSeries

/-! PDF 101. For a nonzero center a the standard logarithm series has
coefficients (−1)^(n+1)/(n a^n) in positive degrees. Its convergence
radius is finite for every choice of the constant coefficient. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

def complexLogCoefficients (a b : ℂ) (n : ℕ) :=
  if n = 0 then b else (logCoefficients n : ℂ) / a^n

/-- In each positive degree, changing scale by ‖a‖ recovers the
absolute terms of the logarithm series centered at one. -/
theorem complexLogTail (a b : ℂ) (x : ℝ) :
    (fun i => |terms 0 (coefficientNorms (complexLogCoefficients a b)) x (1+i)|) =
      (fun i => |terms 1 logCoefficients (1 + x/‖a‖) (1+i)|) := by
  funext i
  simp only [terms, PowerTerm, definition_4_1_1, coefficientNorms, complexLogCoefficients,
    if_neg (show 1+i ≠ 0 by omega), sub_zero, add_sub_cancel_left, abs_mul, abs_norm,
    norm_div, norm_pow, p098_l46, abs_pow, abs_div, abs_abs, div_pow]
  ring

/-- A supplied proof of finiteness on PDF 101. The scaled series is
absolutely convergent inside ‖a‖ and has harmonic magnitudes at ‖a‖. -/
theorem p101_l04 {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    Radius (coefficientNorms (complexLogCoefficients a b)) = ENNReal.ofReal ‖a‖ := by
  have positive := (p099_l17 ha).1
  have scaled (x : ℝ) :
      Chapter03.AbsolutelyConvergentNumericalSeries
          (terms 0 (coefficientNorms (complexLogCoefficients a b)) x) ↔
        Chapter03.AbsolutelyConvergentNumericalSeries (terms 1 logCoefficients (1 + x/‖a‖)) := by
    unfold Chapter03.AbsolutelyConvergentNumericalSeries
    rw [← convergenceAfterConstant (fun n => |terms 0 _ x n|),
      ← convergenceAfterConstant (fun n => |terms 1 _ (1 + x/‖a‖) n|), complexLogTail]
  apply le_antisymm
  · by_contra! larger
    have endpoint := (scaled ‖a‖).mp (theorem_4_1_6_b (by simpa using larger))
    rw [div_self positive.ne', show (1 : ℝ) + 1 = 2 by norm_num] at endpoint
    exact logarithmNotAbsolutelyConvergentAtTwo endpoint
  · apply radiusLowerBound 0
    intro x inside
    rw [memCentered, sub_zero] at inside
    have scaledInside : 1 + x/‖a‖ ∈ centered 1 1 := by
      rw [memCentered, add_sub_cancel_left, abs_div, abs_norm, div_lt_one positive]
      exact inside
    have absolute := theorem_4_1_6_b (theorem_4_5_6_e_radius.1.inside scaledInside)
    exact numericalConvergenceOfAbsolute ((scaled x).mpr absolute)

abbrev ComplexLogarithmSeriesRadius := @p101_l04

end

end Tao.Analysis2.Chapter04
