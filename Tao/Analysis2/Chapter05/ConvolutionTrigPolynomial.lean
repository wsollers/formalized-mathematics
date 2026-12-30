import Tao.Analysis2.Chapter05.ConvolutionCharacters

/-! PDF 117. Extend the character identity by finite linearity
to every trigonometric polynomial. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

variable {f g : ℝ → ℂ}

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

/-- PDF 117, lines 18–29. Distribute the convolution through
the finite expansion, then evaluate it on each character. -/
theorem p117_l18 (periodic : ContinuousPeriodic f) (N : ℕ) (c : ℤ → ℂ) :
    PeriodicConvolution f (trigSum N c) =
      trigSum N (fun n => ContinuousFourierTransform ⟨f, periodic⟩ n * c n) := by
  calc
    PeriodicConvolution f (trigSum N c) =
        ∑ n ∈ frequencyBand N, PeriodicConvolution f (characterTerm (c n) n) :=
      convolutionFiniteSum (frequencyBand N) (fun n => characterTerm (c n) n)
        periodic (fun n _ => scalePeriodic (c n) (p113_l29 n))
    _ = ∑ n ∈ frequencyBand N, fun x => c n * PeriodicConvolution f (character n) x := by
      apply Finset.sum_congr rfl
      intro n _
      exact convolutionScaleRight periodic (p113_l29 n) (c n)
    _ = trigSum N (fun n => ContinuousFourierTransform ⟨f, periodic⟩ n * c n) := by
      unfold trigSum
      apply Finset.sum_congr rfl
      intro n _
      rw [p117_l05 periodic]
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
