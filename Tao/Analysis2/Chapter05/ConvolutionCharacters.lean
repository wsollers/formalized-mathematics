import Tao.Analysis2.Chapter05.ConvolutionLaws
import Tao.Analysis2.Chapter05.FourierCoefficients

/-! PDF 117. Factor the free character out of the integral.
The negative frequency inside the integral gives the Fourier coefficient. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Chapter04

variable {f g : ℝ → ℂ}

theorem translatedCharacter (n : ℤ) (x y : ℝ) :
    character n (x - y) = character (-n) y * character n x := by
  unfold character definition_5_3_1 harmonic imaginaryExp angle
  rw [← exercise_4_6_12_add]
  congr 1
  push_cast
  ring

theorem p117_l05 (periodic : ContinuousPeriodic f) (n : ℤ) :
    PeriodicConvolution f (character n) =
      characterTerm (ContinuousFourierTransform ⟨f, periodic⟩ n) n := by
  funext x
  have factor : (fun y => f y * character n (x - y)) =
      (fun y => character n x * (f y * character (-n) y)) := by
    funext y
    rw [translatedCharacter]
    ring
  unfold PeriodicConvolution characterTerm
  rw [factor, mul_comm (ContinuousFourierTransform _ _)]
  exact ((fourierCharacterArea ⟨f, periodic⟩ n).scale (character n x)).value

abbrev ConvolutionWithCharacter := @p117_l05

end

end Tao.Analysis2.Chapter05
