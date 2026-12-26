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

end

end Tao.Analysis2.Chapter04
