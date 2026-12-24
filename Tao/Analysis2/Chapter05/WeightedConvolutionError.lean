import Tao.Analysis2.Chapter05.FejerEstimates
import Tao.Analysis2.Chapter05.ConvolutionTrigPolynomial

/-! PDF 118–119. Subtract the convolution from the integral of
the constant value times the kernel. The complex norm inequality
leaves a real integral against a nonnegative kernel of mass one. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Set MeasureTheory Tao.Analysis1.Chapter11

variable {f P : ℝ → ℂ} {ε δ M : ℝ}

theorem kernelContinuous (hp : PeriodicApproximateIdentity ε δ P) :
    ContinuousPeriodic P := hp.2.2.2.1

theorem kernelNonneg (hp : PeriodicApproximateIdentity ε δ P) (x : ℝ) : 0 ≤ (P x).re :=
  (hp.2.2.2.2.1 x).2

theorem kernelNorm (hp : PeriodicApproximateIdentity ε δ P) (x : ℝ) : ‖P x‖ = (P x).re := by
  have he : P x = ((P x).re:ℂ) := Complex.ext rfl (hp.2.2.2.2.1 x).1
  exact (congrArg (fun z : ℂ => ‖z‖) he).trans (Complex.norm_of_nonneg (kernelNonneg hp x))

theorem kernelMass (hp : PeriodicApproximateIdentity ε δ P) :
    (∫ y in (0:ℝ)..1, (P y).re) = 1 := by
  have hc := (kernelContinuous hp).2
  have he := hp.2.2.2.2.2.1
  rw [complexIntegralBridge zero_le_one hc] at he
  have h := continuousComplexIntegral zero_le_one hc
  rw [he] at h
  exact (continuousRealIntegral zero_le_one (Complex.continuous_re.comp hc)).unique h.1

def weightedError (f P : ℝ → ℂ) (x y : ℝ) := ‖f x - f (x-y)‖ * (P y).re

theorem weightedContinuous (hf : ContinuousPeriodic f) (hp : ContinuousPeriodic P) (x : ℝ) :
    Continuous (weightedError f P x) := by
  have hc := hf.2
  have hd := hp.2
  unfold weightedError
  fun_prop

theorem p119_l03 (hf : ContinuousPeriodic f) (hp : PeriodicApproximateIdentity ε δ P)
    (x : ℝ) : ‖f x - PeriodicConvolution f P x‖ ≤ ∫ y in (0:ℝ)..1, weightedError f P x y := by
  have hc := kernelContinuous hp
  have he := hp.2.2.2.2.2.1
  rw [complexIntegralBridge zero_le_one hc.2] at he
  have hv : f x = ∫ y in (0:ℝ)..1, P y * f x := by
    rw [intervalIntegral.integral_mul_const,he,one_mul]
  rw [lemma_5_4_4_b hf hc,periodicConvolutionBridge hc.2 hf.2]
  calc
    _ = ‖∫ y in (0:ℝ)..1, P y * f x - P y * f (x-y)‖ := by
      rw [intervalIntegral.integral_sub
        ((show Continuous (fun y => P y * f x) from hc.2.mul continuous_const).intervalIntegrable _ _)
        ((convolutionIntegrand hc.2 hf.2 x).intervalIntegrable _ _),← hv]
    _ ≤ ∫ y in (0:ℝ)..1, ‖P y * f x - P y * f (x-y)‖ :=
      intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ = _ := by
      simp only [← mul_sub,norm_mul,kernelNorm hp,weightedError]
      simp only [mul_comm]

abbrev WeightedConvolutionEstimate := @p119_l03

theorem p119_l60 (hf : ContinuousPeriodic f) (hp : ContinuousPeriodic P) (x δ : ℝ) :
    (∫ y in (0:ℝ)..1, weightedError f P x y) =
    (∫ y in (0:ℝ)..δ, weightedError f P x y) +
    (∫ y in δ..(1-δ), weightedError f P x y) +
    (∫ y in (1-δ)..1, weightedError f P x y) := by
  have hc := weightedContinuous hf hp x
  rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _),intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]

abbrev SplitWeightedIntegral := @p119_l60

theorem nearKernelEstimate (hf : ContinuousPeriodic f)
    (hp : PeriodicApproximateIdentity ε δ P) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (x : ℝ)
    (h : ∀ y ∈ Icc a b, ‖f x - f (x-y)‖ ≤ ε) :
    (∫ y in a..b, weightedError f P x y) ≤ ε := by
  have hc := kernelContinuous hp
  have hr : Continuous (fun y => (P y).re) := Complex.continuous_re.comp hc.2
  calc
    _ ≤ ∫ y in a..b, ε * (P y).re :=
      intervalIntegral.integral_mono_on hab ((weightedContinuous hf hc x).intervalIntegrable _ _)
        ((continuous_const.mul hr).intervalIntegrable _ _)
        (fun y hy => mul_le_mul_of_nonneg_right (h y hy) (kernelNonneg hp y))
    _ ≤ ε * (∫ y in (0:ℝ)..1, (P y).re) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval ha hab hb
        (.of_forall (kernelNonneg hp)) (hr.intervalIntegrable _ _)) hp.1.le
    _ = ε := by rw [kernelMass hp,mul_one]

end

end Tao.Analysis2.Chapter05
