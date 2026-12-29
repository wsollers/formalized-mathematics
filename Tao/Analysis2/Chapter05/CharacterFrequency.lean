import Tao.Analysis2.Chapter05.PeriodicContinuity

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

/-- PDF 113, line 29. At every integer frequency the harmonic is
unchanged by translation by one, and it is continuous on all of ℝ. -/
theorem p113_l29 (n : ℤ) : ContinuousPeriodic (character n) := by
  have periodOne : Periodic 1 (character n) := (example_5_1_4 n).2.2
  have continuous : Continuous (character n) := (p109_l17 n).2.2.2
  exact ⟨periodOne, continuous⟩

abbrev ContinuousPeriodicCharacter := p113_l29

end Tao.Analysis2.Chapter05
