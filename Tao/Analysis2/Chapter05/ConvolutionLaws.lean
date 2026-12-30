import Tao.Analysis2.Chapter05.PeriodicConvolution
import Tao.Analysis2.Chapter05.ContinuousNormLaws

/-! Lemma 5.4.4 and Exercise 5.4.2 (PDF 116–117, 120).
Reflect the integration variable and translate the part up to zero
by one period. Oriented intervals allow the same cutting identity
for all real shifts. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

variable {f g h : ℝ → ℂ}

theorem shiftedUnitIntegral (hf : ContinuousPeriodic f) (x : ℝ) :
    (∫ t in (x-1)..x, f t) = ∫ t in (0:ℝ)..1, f t := by
  have he := intervalIntegral.integral_comp_add_right (a := x-1) (b := 0) f 1
  simp only [hf.1.2,sub_add_cancel,zero_add] at he
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.2.intervalIntegrable (x-1) 0)
    (hf.2.intervalIntegrable 0 x),he,add_comm,intervalIntegral.integral_add_adjacent_intervals
    (hf.2.intervalIntegrable 0 x) (hf.2.intervalIntegrable x 1)]

theorem periodicIntegrand (hf : ContinuousPeriodic f) (hg : ContinuousPeriodic g) (x : ℝ) :
    ContinuousPeriodic (fun t => f t * g (x-t)) := by
  refine ⟨⟨zero_lt_one,fun t => ?_⟩,convolutionIntegrand hf.2 hg.2 x⟩
  change f (t+1) * g (x-(t+1)) = f t * g (x-t)
  have he := hg.1.2 (x-(t+1))
  rw [show x-(t+1)+1 = x-t by ring] at he
  rw [hf.1.2,he]

theorem lemma_5_4_4_b (hf : ContinuousPeriodic f) (hg : ContinuousPeriodic g) :
    PeriodicConvolution f g = PeriodicConvolution g f := by
  funext x
  rw [periodicConvolutionBridge hf.2 hg.2,periodicConvolutionBridge hg.2 hf.2,
    ← shiftedUnitIntegral (periodicIntegrand hg hf x) x]
  have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun t => g t * f (x-t)) x
  simp only [sub_zero,sub_sub_cancel] at he
  rw [← he]
  simp only [mul_comm]

abbrev PeriodicConvolutionCommutative := @lemma_5_4_4_b

theorem convolutionAddRight (hf : ContinuousPeriodic f) (hg : ContinuousPeriodic g)
    (hh : ContinuousPeriodic h) :
    PeriodicConvolution f (g+h) = PeriodicConvolution f g + PeriodicConvolution f h := by
  funext x
  rw [Pi.add_apply,periodicConvolutionBridge hf.2 (sumPeriodic hg hh).2,
    periodicConvolutionBridge hf.2 hg.2,periodicConvolutionBridge hf.2 hh.2]
  simp only [Pi.add_apply,mul_add]
  exact intervalIntegral.integral_add ((convolutionIntegrand hf.2 hg.2 x).intervalIntegrable _ _)
    ((convolutionIntegrand hf.2 hh.2 x).intervalIntegrable _ _)

theorem convolutionScaleLeft (hf : ContinuousPeriodic f) (hg : ContinuousPeriodic g) (c : ℂ) :
    PeriodicConvolution (fun t => c * f t) g = fun t => c * PeriodicConvolution f g t := by
  funext x
  rw [periodicConvolutionBridge (scalePeriodic c hf).2 hg.2,
    periodicConvolutionBridge hf.2 hg.2]
  simp only [mul_assoc,intervalIntegral.integral_const_mul]

theorem convolutionScaleRight (hf : ContinuousPeriodic f) (hg : ContinuousPeriodic g) (c : ℂ) :
    PeriodicConvolution f (fun t => c * g t) = fun t => c * PeriodicConvolution f g t := by
  rw [lemma_5_4_4_b hf (scalePeriodic c hg),convolutionScaleLeft hg hf,lemma_5_4_4_b hg hf]

theorem lemma_5_4_4_c (hf : ContinuousPeriodic f) (hg : ContinuousPeriodic g)
    (hh : ContinuousPeriodic h) (c : ℂ) :
    PeriodicConvolution f (g+h) = PeriodicConvolution f g + PeriodicConvolution f h ∧
    PeriodicConvolution (f+g) h = PeriodicConvolution f h + PeriodicConvolution g h ∧
    (fun t => c * PeriodicConvolution f g t) = PeriodicConvolution (fun t => c * f t) g ∧
    PeriodicConvolution (fun t => c * f t) g = PeriodicConvolution f (fun t => c * g t) := by
  refine ⟨convolutionAddRight hf hg hh,?_,(convolutionScaleLeft hf hg c).symm,
    (convolutionScaleLeft hf hg c).trans (convolutionScaleRight hf hg c).symm⟩
  rw [lemma_5_4_4_b (sumPeriodic hf hg) hh,convolutionAddRight hh hf hg,
    lemma_5_4_4_b hh hf,lemma_5_4_4_b hh hg]

abbrev PeriodicConvolutionBilinear := @lemma_5_4_4_c

abbrev exercise_5_4_2 := And.intro (@lemma_5_4_4_a)
  (And.intro (@lemma_5_4_4_b) (@lemma_5_4_4_c))
abbrev VerifyPeriodicConvolution := exercise_5_4_2

end

end Tao.Analysis2.Chapter05
