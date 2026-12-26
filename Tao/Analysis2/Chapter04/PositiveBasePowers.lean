import Tao.Analysis2.Chapter04.ComplexExponential
import Tao.Analysis2.Chapter04.LogarithmLaws

/-! PDF 100, lines 64–66. Tao uses e^z and exp(z) interchangeably and
mentions the possibility of other positive real bases. The construction
below uses the real logarithm on its positive domain. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

def p100_l65 (a : ℝ) (_ha : 0 < a) (z : ℂ) : ℂ :=
  complexExp (z * (seriesLog a : ℂ))

abbrev PositiveBaseComplexPower := p100_l65

/-- For Euler’s number the proposed construction gives Tao’s notation. -/
theorem complexPowerAtEulerNumber (z : ℂ) :
    PositiveBaseComplexPower eulerNumber eulerPositive z = complexExp z := by
  have logarithm : seriesLog eulerNumber = 1 := seriesLogExp 1
  rw [PositiveBaseComplexPower, p100_l65, logarithm, Complex.ofReal_one, mul_one]

/-- The construction on PDF 100 extends the real power function of §4.5. -/
theorem p100_l65_real {a : ℝ} (ha : 0 < a) (x : ℝ) :
    PositiveBaseComplexPower a ha x = ((a ^ x : ℝ) : ℂ) := by
  calc
    PositiveBaseComplexPower a ha x = complexExp ((x * seriesLog a : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul]
      rfl
    _ = (seriesExp (x * seriesLog a) : ℂ) := complexExpReal _
    _ = ((a ^ x : ℝ) : ℂ) := by rw [powerAsExponential ha]

abbrev ComplexPowerExtendsReal := @p100_l65_real

end

end Tao.Analysis2.Chapter04
