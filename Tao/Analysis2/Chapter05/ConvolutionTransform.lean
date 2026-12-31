import Tao.Analysis2.Chapter05.UnboundedFourierSums
import Tao.Analysis2.Chapter05.FiniteFourierInversion

/-! Exercise 5.5.3, PDF 123. First compute the transform of
a convolution with a trigonometric polynomial, extending the
coefficients by zero. Then approximate a general second factor
uniformly and bound the convolution error in the supremum norm. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

variable {f g P : ℝ → ℂ}

theorem exercise_5_5_3_polynomial (hf : ContinuousPeriodic f) (N : ℕ) (c : ℤ → ℂ)
    (hP : P = trigSum N c) (n : ℤ) :
    FourierTransform (PeriodicConvolution f P) n = FourierTransform f n * truncated N c n ∧
    FourierTransform (PeriodicConvolution f P) n = FourierTransform f n * FourierTransform P n := by
  subst P
  rw [p117_l18 hf, ← fourierTransformExtension ⟨f, hf⟩]
  unfold FourierTransform
  rw [extendedTrigCoefficient,extendedTrigCoefficient]
  unfold truncated
  split <;> simp

abbrev ConvolutionTransformPolynomial := @exercise_5_5_3_polynomial

theorem coefficientSupBound (hf : ContinuousPeriodic f) (hg : ContinuousPeriodic g) (n : ℤ) :
    dist (FourierTransform f n) (FourierTransform g n) ≤ PeriodicSup (f-g) := by
  have estimate := continuousCoefficientDifference (asPeriodic hf) (asPeriodic hg) n
  rw [p109_l35] at estimate
  simp only [← fourierTransformExtension] at estimate
  exact estimate

theorem convolutionDifferenceSup (hf : ContinuousPeriodic f) (hg : ContinuousPeriodic g)
    (hP : ContinuousPeriodic P) {M ε : ℝ} (hM : 0 < M) (hb : ∀ x, ‖f x‖ ≤ M)
    (hε : PeriodicSup (g-P) ≤ ε) :
    PeriodicSup (PeriodicConvolution f g - PeriodicConvolution f P) ≤ M*ε := by
  apply periodicSupLe
  intro x
  rw [Pi.sub_apply,periodicConvolutionBridge hf.2 hg.2,periodicConvolutionBridge hf.2 hP.2,
    ← intervalIntegral.integral_sub ((convolutionIntegrand hf.2 hg.2 x).intervalIntegrable _ _)
      ((convolutionIntegrand hf.2 hP.2 x).intervalIntegrable _ _)]
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := M*ε) (fun t _ => ?_)) (by simp)
  rw [← mul_sub,norm_mul]
  exact mul_le_mul (hb t) ((periodicSupBound (subPeriodic hg hP) (x-t)).trans hε)
    (norm_nonneg _) hM.le

theorem exercise_5_5_3 (hf : ContinuousPeriodic f) (hg : ContinuousPeriodic g) (n : ℤ) :
    FourierTransform (PeriodicConvolution f g) n = FourierTransform f n * FourierTransform g n := by
  obtain ⟨M,hM,hb⟩ := lemma_5_1_5_a hf
  apply dist_eq_zero.mp
  apply le_antisymm _ dist_nonneg
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add]
  let δ := ε/(M + ‖FourierTransform f n‖)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨P,⟨hP,N,c,he⟩,hp⟩ := theorem_5_4_1 hg hδ
  have hu := (coefficientSupBound (lemma_5_4_4_a hf hg) (lemma_5_4_4_a hf hP) n).trans
    (convolutionDifferenceSup hf hg hP hM hb hp)
  have hv := (coefficientSupBound hg hP n).trans hp
  refine (dist_triangle _ (FourierTransform (PeriodicConvolution f P) n) _).trans ?_
  have heq : ε = M*δ + ‖FourierTransform f n‖*δ := by
    rw [← add_mul]
    exact (mul_div_cancel₀ _ (by positivity : M + ‖FourierTransform f n‖ ≠ 0)).symm
  rw [heq]
  apply add_le_add hu
  rw [(exercise_5_5_3_polynomial hf N c he n).2,dist_comm,dist_eq_norm,← mul_sub,norm_mul]
  rw [dist_eq_norm] at hv
  exact mul_le_mul_of_nonneg_left hv (norm_nonneg _)

abbrev ConvolutionTransform := @exercise_5_5_3

end

end Tao.Analysis2.Chapter05
