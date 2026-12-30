import Tao.Analysis2.Chapter05.FiniteFourierInversion
import Tao.Analysis2.Chapter05.UnitConvolution

/-! The first part of Lemma 5.4.4
(PDF 116, 120). Apply uniform continuity of one factor and boundedness
of the other under the integral. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Set Filter Topology

variable {f g : ℝ → ℂ}

theorem lemma_5_4_4_a (hf : ContinuousPeriodic f) (hg : ContinuousPeriodic g) :
    ContinuousPeriodic (PeriodicConvolution f g) := by
  refine ⟨⟨zero_lt_one,fun x => ?_⟩,(exercise_5_4_2_hint hf hg).continuous⟩
  unfold PeriodicConvolution
  congr 1
  funext t
  rw [show x+1-t = x-t+1 by ring,hg.1.2]

abbrev ConvolutionClosed := @lemma_5_4_4_a

end

end Tao.Analysis2.Chapter05
