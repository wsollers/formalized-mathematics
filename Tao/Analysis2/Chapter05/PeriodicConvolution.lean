import Tao.Analysis2.Chapter05.FiniteFourierInversion
import Tao.Analysis2.Chapter05.UnitConvolution

/-! The first part of Lemma 5.4.4
(PDF 116, 120). Apply uniform continuity of one factor and boundedness
of the other under the integral. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Set Filter Topology

variable {f g : ℝ → ℂ}

theorem exercise_5_4_2_hint (hf : ContinuousPeriodic f) (hg : ContinuousPeriodic g) :
    UniformContinuous (PeriodicConvolution f g) := by
  obtain ⟨M,hM,hm⟩ := lemma_5_1_5_a hf
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp (p118_l68 hg)
    (ε/2/M) (div_pos (half_pos hε) hM)
  refine ⟨δ,hδ,fun x y hxy => ?_⟩
  rw [periodicConvolutionBridge hf.2 hg.2 x,periodicConvolutionBridge hf.2 hg.2 y,
    dist_eq_norm,← intervalIntegral.integral_sub
      ((convolutionIntegrand hf.2 hg.2 x).intervalIntegrable _ _)
      ((convolutionIntegrand hf.2 hg.2 y).intervalIntegrable _ _)]
  refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ε/2) (fun t _ => ?_)) (by simpa using half_lt_self hε)
  rw [← mul_sub,norm_mul]
  have ht := h (show dist (x-t) (y-t) < δ by rwa [dist_sub_right])
  rw [dist_eq_norm] at ht
  exact (mul_le_mul_of_nonneg_right (hm t) (norm_nonneg _)).trans
    (by rw [mul_comm]; exact (le_div_iff₀ hM).mp ht.le)

abbrev ConvolutionUniformEstimate := @exercise_5_4_2_hint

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
