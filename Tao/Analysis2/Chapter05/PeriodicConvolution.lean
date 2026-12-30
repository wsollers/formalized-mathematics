import Tao.Analysis2.Chapter05.UnitConvolution

/-! Lemma 5.4.4(a), PDF 116. The uniform estimate of Exercise 5.4.2
gives continuity. Adding a period to x leaves the integrand unchanged. -/

namespace Tao.Analysis2.Chapter05

open Chapter02

variable {f g : ℝ → ℂ}

theorem lemma_5_4_4_a (first : ContinuousPeriodic f) (second : ContinuousPeriodic g) :
    ContinuousPeriodic (PeriodicConvolution f g) := by
  have uniform := uniformBridge.mpr (exercise_5_4_2_hint first second)
  refine ⟨⟨zero_lt_one, fun x => ?_⟩, continuousBridge.mp (p044_l18 uniform)⟩
  apply congrArg (complexDarbouxIntegral 0 1)
  funext t
  rw [show x + 1 - t = x - t + 1 by ring, second.1.2]

abbrev ConvolutionClosed := @lemma_5_4_4_a

end Tao.Analysis2.Chapter05
