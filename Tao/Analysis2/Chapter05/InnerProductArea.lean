import Tao.Analysis2.Chapter05.ComplexIntegralExamples

/-! Remark 5.2.4 (PDF 111). Bound the integrand on the whole line,
then integrate its continuous components on the closed unit interval. -/

namespace Tao.Analysis2.Chapter05

open Chapter03 Set
open scoped ComplexConjugate

variable {f g : ℝ → ℂ}

lemma conjugatedPeriodic (periodic : ContinuousPeriodic g) :
    ContinuousPeriodic (fun x => conj (g x)) :=
  ⟨⟨zero_lt_one, fun x => congrArg conj (periodic.1.2 x)⟩, periodic.2.star⟩

private lemma continuousUnitArea {h : ℝ → ℝ} {M : ℝ}
    (continuous : Continuous h) (bound : ∀ x, |h x| ≤ M) :
    ClosedIntervalArea h 0 1 (lowerDarboux h 0 1) := by
  obtain ⟨s, area⟩ := continuousIntervalArea
    (show ContinuousOn h (Icc 0 1) from continuous.continuousOn)
  simp only [ClosedIntervalArea, if_pos zero_le_one] at area ⊢
  have lower := (darbouxBounds (f := h) zero_le_one ⟨M, fun x _ => bound x⟩).1
  rw [lower.unique area.lower]
  exact area

theorem remark_5_2_4 (first : ContinuousPeriodic f) (second : ContinuousPeriodic g) :
    ComplexArea 0 1 (fun x => f x * conj (g x))
      (ContinuousPeriodicInner ⟨f, first⟩ ⟨g, second⟩) := by
  have product : ContinuousPeriodic (fun x => f x * conj (g x)) :=
    (lemma_5_1_5_b first (conjugatedPeriodic second) 1).2.2.1
  obtain ⟨M, _, bound⟩ := lemma_5_1_5_a product
  exact ⟨continuousUnitArea (Complex.continuous_re.comp product.2)
      (fun x => (Complex.abs_re_le_norm _).trans (bound x)),
    continuousUnitArea (Complex.continuous_im.comp product.2)
      (fun x => (Complex.abs_im_le_norm _).trans (bound x))⟩

abbrev InnerProductIntegrable := @remark_5_2_4

/-- Every complex value occurs. Take the constant c against the constant one. -/
theorem constantAgainstOne (c : ℂ) :
    ContinuousPeriodicInner ⟨fun _ => c, p109_l18 c⟩ ⟨fun _ => 1, p109_l18 1⟩ = c := by
  apply (remark_5_2_4 (p109_l18 c) (p109_l18 1)).unique
  simp only [map_one, mul_one, ComplexArea, remark_5_2_2, ClosedIntervalArea, if_pos zero_le_one]
  constructor
  · simpa using RiemannArea.constant zero_le_one c.re
  · simpa using RiemannArea.constant zero_le_one c.im

/-- Conjugation leaves the real area fixed and negates the imaginary area. -/
lemma ComplexArea.conjugate {a b : ℝ} {u : ℂ} (area : ComplexArea a b f u) :
    ComplexArea a b (fun x => conj (f x)) (conj u) := by
  refine ⟨area.1, ?_⟩
  simpa only [Complex.neg_im, Complex.conj_im] using area.neg.2

/-- Lemma 5.2.5(a), PDF 111. The integrands in the two orders
are complex conjugates, so uniqueness gives Hermitian symmetry. -/
theorem lemma_5_2_5_a (first : ContinuousPeriodic f) (second : ContinuousPeriodic g) :
    ContinuousPeriodicInner ⟨g, second⟩ ⟨f, first⟩ =
      conj (ContinuousPeriodicInner ⟨f, first⟩ ⟨g, second⟩) := by
  have swapped : (fun x => conj (f x * conj (g x))) = (fun x => g x * conj (f x)) := by
    funext x
    rw [map_mul, starRingEnd_self_apply, mul_comm]
  have conjugated := (remark_5_2_4 first second).conjugate
  rw [swapped] at conjugated
  exact (remark_5_2_4 second first).unique conjugated

abbrev PeriodicHermitian := @lemma_5_2_5_a

end Tao.Analysis2.Chapter05
