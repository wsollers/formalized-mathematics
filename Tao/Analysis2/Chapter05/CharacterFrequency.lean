import Tao.Analysis2.Chapter05.IntegralFrequencies

/-! Definition 5.3.1, PDF 113. The character of integer frequency n
is the harmonic from Example 5.1.4, evaluated at the real frequency n. -/

namespace Tao.Analysis2.Chapter05

open Chapter04

noncomputable def definition_5_3_1 (n : ℤ) : ℝ → ℂ := harmonic n

noncomputable abbrev character := definition_5_3_1

/-- The exponential formula in the order of factors printed in §5.3. -/
theorem characterExponential (n : ℤ) (x : ℝ) :
    character n x = complexExp (2 * (firstSineZero : ℂ) * Complex.I * n * x) := by
  unfold character definition_5_3_1 harmonic imaginaryExp angle
  congr 1
  push_cast
  ring

end Tao.Analysis2.Chapter05
