import Tao.Analysis2.Chapter05.TrigPolynomialExamples
import Tao.Analysis2.Chapter05.FourierDerivative

/-! Exercise 5.5.1 (PDF 123). Split the exponential into cosine
and sine and pair each positive frequency with its opposite. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Chapter03 Complex Filter Topology

variable {f : ℝ → ℂ}

def cosineCoefficient (f : ℝ → ℂ) (n : ℕ) :=
  2 * complexIntegral 0 1 (fun t => f t * cosineWave n t)

def sineCoefficient (f : ℝ → ℂ) (n : ℕ) :=
  2 * complexIntegral 0 1 (fun t => f t * sineWave n t)

theorem trigCoefficients (hf : ContinuousPeriodic f) (n : ℕ) :
    FourierTransform f n = (cosineCoefficient f n - I * sineCoefficient f n)/2 ∧
    FourierTransform f (-n) = (cosineCoefficient f n + I * sineCoefficient f n)/2 := by
  have hc : Continuous (fun t => f t * cosineWave n t) := by
    simpa using! hf.2.mul (p109_l17 n).2.1.2
  have hs : Continuous (fun t => f t * sineWave n t) := by
    simpa using! hf.2.mul (p109_l17 n).1.2
  have hi : Continuous (fun t => I * (f t * sineWave n t)) := continuous_const.mul hs
  rw [transformIntegral hf.2,transformIntegral hf.2,neg_neg,
    cosineCoefficient,sineCoefficient,complexIntegralBridge zero_le_one hs,
    complexIntegralBridge zero_le_one hc]
  have h₁ (t : ℝ) : f t * character (-n) t = f t * cosineWave n t - I * (f t * sineWave n t) := by
    rw [oppositeCharacterFormula,Int.cast_natCast]
    ring
  have h₂ (t : ℝ) : f t * character n t = f t * cosineWave n t + I * (f t * sineWave n t) := by
    rw [characterFormula,Int.cast_natCast]
    ring
  simp_rw [h₁,h₂]
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hi.intervalIntegrable _ _),
    intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hi.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  constructor <;> ring

theorem trigPair (hf : ContinuousPeriodic f) (n : ℕ) (x : ℝ) :
    FourierTransform f n * character n x + FourierTransform f (-n) * character (-n) x =
    cosineCoefficient f n * cosineWave n x + sineCoefficient f n * sineWave n x := by
  rw [(trigCoefficients hf n).1,(trigCoefficients hf n).2,
    oppositeCharacterFormula,characterFormula,Int.cast_natCast]
  linear_combination -sineCoefficient f n * sineWave n x * I_sq

def trigFourierSum (N : ℕ) (f : ℝ → ℂ) (x : ℝ) :=
  cosineCoefficient f 0 / 2 + ∑ k ∈ Finset.range N,
    (cosineCoefficient f (k+1) * cosineWave (k+1) x + sineCoefficient f (k+1) * sineWave (k+1) x)

theorem splitFrequencyBand {A : Type*} [AddCommMonoid A] (u : ℤ → A) (N : ℕ) :
    ∑ n ∈ frequencyBand N, u n = u 0 + ∑ k ∈ Finset.range N, (u (k+1) + u (-((k:ℤ)+1))) := by
  induction N with
  | zero => simp [frequencyBand]
  | succ N ih =>
    have he : frequencyBand (N+1) =
        insert (-((N:ℤ)+1)) (insert ((N:ℤ)+1) (frequencyBand N)) := by
      ext n
      simp only [inFrequencyBand,Finset.mem_insert]
      omega
    have hl : -((N:ℤ)+1) ∉ insert ((N:ℤ)+1) (frequencyBand N) := by
      simp only [Finset.mem_insert,inFrequencyBand]
      omega
    have hr : (N:ℤ)+1 ∉ frequencyBand N := by rw [inFrequencyBand]; omega
    rw [he,Finset.sum_insert hl,Finset.sum_insert hr,ih,Finset.sum_range_succ]
    ac_rfl

theorem trigPartialSums (hf : ContinuousPeriodic f) (N : ℕ) :
    trigFourierSum N f = fourierSum N f := by
  funext x
  rw [trigFourierSum,fourierSum,trigSumAt,splitFrequencyBand]
  congr 1
  · have h := trigCoefficients hf 0
    rw [Nat.cast_zero,neg_zero] at h
    rw [characterZero,Pi.one_apply,mul_one]
    linear_combination -(h.1 + h.2)/2
  · apply Finset.sum_congr rfl
    intro k _
    simpa only [Nat.cast_add,Nat.cast_one] using (trigPair hf (k+1) x).symm

theorem exercise_5_5_1_a (hf : ContinuousPeriodic f) :
    Tendsto (fun N => PeriodicNorm (f-trigFourierSum N f)) atTop (𝓝 0) := by
  simp_rw [trigPartialSums hf]
  exact extendedFourierResidualLimit hf

abbrev TrigFourierMeanSquareConvergence := @exercise_5_5_1_a

theorem exercise_5_5_1_b (hf : ContinuousPeriodic f)
    (ha : Summable (fun k : ℕ => ‖cosineCoefficient f (k+1)‖))
    (hb : Summable (fun k : ℕ => ‖sineCoefficient f (k+1)‖)) :
    UniformLimitIn dist (fun N => trigFourierSum N f) f := by
  simp_rw [trigPartialSums hf]
  apply extendedAbsoluteFourierUniformLimit hf
  have hu : Summable (cosineCoefficient f) :=
    summable_norm_iff.mp ((summable_nat_add_iff 1).mp ha)
  have hv : Summable (sineCoefficient f) :=
    summable_norm_iff.mp ((summable_nat_add_iff 1).mp hb)
  apply Summable.norm
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · simp_rw [fun n => (trigCoefficients hf n).1]
    exact (hu.sub (hv.mul_left I)).div_const _
  · simp_rw [fun n => (trigCoefficients hf n).2]
    exact (hu.add (hv.mul_left I)).div_const _

abbrev TrigFourierUniformConvergence := @exercise_5_5_1_b

end

end Tao.Analysis2.Chapter05
