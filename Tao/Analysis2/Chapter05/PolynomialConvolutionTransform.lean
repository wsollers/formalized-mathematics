import Tao.Analysis2.Chapter05.ConvolutionTrigPolynomial

/-! Exercise 5.5.3, first assertion (PDF 123).
Convolve the given expansion term by term and recover
the coefficients of both trigonometric polynomials. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

def convolutionInput (f g : ContinuousPeriodicFunction) : ContinuousPeriodicFunction :=
  ⟨PeriodicConvolution f.val g.val, lemma_5_4_4_a f.property g.property⟩

theorem exercise_5_5_3_polynomial (f P : ContinuousPeriodicFunction) (N : ℕ) (c : ℤ → ℂ)
    (expansion : P.val = trigSum N c) (n : ℤ) :
    ContinuousFourierTransform (convolutionInput f P) n =
      ContinuousFourierTransform f n * truncated N c n ∧
    ContinuousFourierTransform (convolutionInput f P) n =
      ContinuousFourierTransform f n * ContinuousFourierTransform P n := by
  have polynomial : P = trigSumFunction N c := Subtype.ext expansion
  have convolution : convolutionInput f P =
      trigSumFunction N (fun k => ContinuousFourierTransform f k * c k) := by
    apply Subtype.ext
    change PeriodicConvolution f.val P.val = trigSum N _
    rw [expansion]
    exact p117_l18 f.property N c
  rw [convolution, polynomial, transformOfTrigSum, transformOfTrigSum]
  unfold truncated
  split <;> simp

abbrev ConvolutionTransformPolynomial := exercise_5_5_3_polynomial

end

end Tao.Analysis2.Chapter05
