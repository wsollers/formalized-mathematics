import Tao.Analysis2.Chapter05.ConvolutionLaws
import Tao.Analysis2.Chapter05.FiniteFourierInversion

/-! PDF 117. Take the character in the free variable out of the
integral, leaving the Fourier coefficient. Extend by finite linearity
to every trigonometric polynomial. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Chapter04

variable {f g : ℝ → ℂ}

theorem translatedCharacter (n : ℤ) (x y : ℝ) :
    character n (x-y) = character (-n) y * character n x := by
  unfold character definition_5_3_1 harmonic imaginaryExp angle
  rw [← exercise_4_6_12_add]
  congr 1
  push_cast
  ring

theorem p117_l05 (hf : ContinuousPeriodic f) (n : ℤ) :
    PeriodicConvolution f (character n) = characterTerm (FourierTransform f n) n := by
  funext x
  have hc : Continuous (fun t => f t * character (-n) t) := hf.2.mul (p113_l29 (-n)).2
  rw [periodicConvolutionBridge hf.2 (p113_l29 n).2,characterTerm,extendedCoefficientIntegral,
    complexIntegralBridge zero_le_one hc,← intervalIntegral.integral_mul_const]
  simp only [translatedCharacter n x,mul_assoc]

abbrev ConvolutionWithCharacter := @p117_l05

theorem convolutionFiniteSum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℂ)
    (hf : ContinuousPeriodic f) (hF : ∀ i ∈ s, ContinuousPeriodic (F i)) :
    PeriodicConvolution f (∑ i ∈ s, F i) =
      ∑ i ∈ s, PeriodicConvolution f (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    funext x
    rw [periodicConvolutionBridge hf.2 (show Continuous (0:ℝ → ℂ) from continuous_const)]
    simp
  | @insert a s ha ih =>
    have h : ∀ i ∈ s, ContinuousPeriodic (F i) :=
      fun i hi => hF i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha,Finset.sum_insert ha,convolutionAddRight hf
      (hF _ (Finset.mem_insert_self ..)) (periodicFiniteSum s F h),ih h]

theorem p117_l18 (hf : ContinuousPeriodic f) (N : ℕ) (c : ℤ → ℂ) :
    PeriodicConvolution f (trigSum N c) = trigSum N (fun n => FourierTransform f n * c n) := by
  unfold trigSum
  rw [convolutionFiniteSum (frequencyBand N) (fun n => characterTerm (c n) n)
    hf (fun n _ => scalePeriodic (c n) (p113_l29 n))]
  apply Finset.sum_congr rfl
  intro n _
  unfold characterTerm
  rw [convolutionScaleRight hf (p113_l29 n),p117_l05 hf]
  funext x
  unfold characterTerm
  ring

abbrev ConvolutionScalesCoefficients := @p117_l18

theorem p117_l30 (hf : ContinuousPeriodic f) (hg : TrigPolynomial g) :
    TrigPolynomial (PeriodicConvolution f g) := by
  obtain ⟨_,N,c,rfl⟩ := hg
  rw [p117_l18 hf]
  exact trigSumPolynomial ..

abbrev ConvolutionPreservesTrigPolynomials := @p117_l30

end

end Tao.Analysis2.Chapter05
