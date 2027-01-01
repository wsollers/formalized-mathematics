import Tao.Analysis2.Chapter05.PolynomialConvolutionTransform
import Tao.Analysis2.Chapter05.PeriodicApproximation
import Tao.Analysis2.Chapter05.UnboundedFourierSums

/-! Exercise 5.5.3, second assertion (PDF 123).
Approximate the second factor uniformly by polynomials
and bound the convolution error in the supremum norm. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Chapter03
open scoped ComplexConjugate

theorem coefficientSupBound (f g : ContinuousPeriodicFunction) (n : ℤ) :
    dist (ContinuousFourierTransform f n) (ContinuousFourierTransform g n) ≤
      PeriodicSup (f.val - g.val) := by
  have estimate := continuousCoefficientDifference (asPeriodic f.property) (asPeriodic g.property) n
  rw [p109_l35] at estimate
  exact estimate

/-- Multiply the integrand by the conjugate of its integral.
The real part then integrates to the squared modulus, and a
constant upper rectangle bounds this real integral. -/
private lemma unitAreaBound {u : ℝ → ℂ} {z : ℂ} {B : ℝ}
    (area : ComplexArea 0 1 u z) (bound : ∀ t, ‖u t‖ ≤ B) : ‖z‖ ≤ B := by
  by_cases vanishes : z = 0
  · rw [vanishes, norm_zero]
    exact (norm_nonneg _).trans (bound 0)
  have realPart := (area.scale (conj z)).1
  rw [ClosedIntervalArea, if_pos zero_le_one] at realPart
  have upper := realPart.mono (RiemannArea.constant zero_le_one (‖z‖ * B)) fun t _ => by
    apply (Complex.re_le_norm _).trans
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (bound t) (norm_nonneg _)
  have square : conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  rw [square, Complex.ofReal_re, sub_zero, mul_one, sq] at upper
  exact (mul_le_mul_iff_right₀ (norm_pos_iff.mpr vanishes)).mp upper

theorem convolutionDifferenceSup (f g P : ContinuousPeriodicFunction) {M ε : ℝ}
    (positive : 0 < M) (bounded : ∀ x, ‖f.val x‖ ≤ M)
    (close : PeriodicSup (g.val - P.val) ≤ ε) :
    PeriodicSup ((convolutionInput f g).val - (convolutionInput f P).val) ≤ M * ε := by
  apply periodicSupLe
  intro x
  have difference := (periodicConvolutionArea f g x).add (periodicConvolutionArea f P x).neg
  rw [Pi.sub_apply, sub_eq_add_neg]
  apply unitAreaBound difference
  intro t
  rw [← sub_eq_add_neg, ← mul_sub, norm_mul]
  exact mul_le_mul (bounded t)
    ((periodicSupBound (periodicDifference g P).property (x-t)).trans close)
    (norm_nonneg _) positive.le

theorem exercise_5_5_3 (f g : ContinuousPeriodicFunction) (n : ℤ) :
    ContinuousFourierTransform (convolutionInput f g) n =
      ContinuousFourierTransform f n * ContinuousFourierTransform g n := by
  obtain ⟨M, positive, bounded⟩ := lemma_5_1_5_a f.property
  apply dist_eq_zero.mp
  apply le_antisymm _ dist_nonneg
  apply le_of_forall_pos_le_add
  intro ε tolerance
  rw [zero_add]
  let δ := ε / (M + ‖ContinuousFourierTransform f n‖)
  have small : 0 < δ := by unfold δ; positivity
  obtain ⟨p, ⟨periodic, N, c, expansion⟩, close⟩ := theorem_5_4_1 g.property small
  let P : ContinuousPeriodicFunction := ⟨p, periodic⟩
  have convolutionError :=
    (coefficientSupBound (convolutionInput f g) (convolutionInput f P) n).trans
      (convolutionDifferenceSup f g P positive bounded close)
  have coefficientError := (coefficientSupBound g P n).trans close
  refine (dist_triangle _ (ContinuousFourierTransform (convolutionInput f P) n) _).trans ?_
  have split : ε = M * δ + ‖ContinuousFourierTransform f n‖ * δ := by
    rw [← add_mul]
    exact (mul_div_cancel₀ _ (by positivity : M + ‖ContinuousFourierTransform f n‖ ≠ 0)).symm
  rw [split]
  apply add_le_add convolutionError
  rw [(exercise_5_5_3_polynomial f P N c expansion n).2, dist_comm, dist_eq_norm, ← mul_sub, norm_mul]
  rw [dist_eq_norm] at coefficientError
  exact mul_le_mul_of_nonneg_left coefficientError (norm_nonneg _)

abbrev ConvolutionTransform := exercise_5_5_3

end

end Tao.Analysis2.Chapter05
