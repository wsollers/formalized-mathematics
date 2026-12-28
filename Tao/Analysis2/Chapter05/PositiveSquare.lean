import Tao.Analysis2.Chapter05.InnerProductArea
import Tao.Analysis2.Chapter03.PositiveArea

/-! The hint to Exercise 5.2.1 (PDF 112). Move the nonzero value into
the unit interval and use a lower rectangle for the squared modulus. -/

namespace Tao.Analysis2.Chapter05

open Chapter03

variable {f : ℝ → ℂ}

noncomputable def squareIntegral (f : ℝ → ℂ) := ∫ t in (0 : ℝ)..1, ‖f t‖ ^ 2

lemma squareIntegralArea (continuous : Continuous f) :
    RiemannArea (fun t => ‖f t‖ ^ 2) 0 1 (squareIntegral f) :=
  continuousComponentArea zero_le_one (continuous.norm.pow 2)

theorem exercise_5_2_1_hint (periodic : ContinuousPeriodic f) (nonzero : f ≠ 0) :
    0 < squareIntegral f := by
  obtain ⟨x, nonzeroAt⟩ := Function.ne_iff.mp nonzero
  obtain ⟨y, inside, sameValue⟩ := p109_l09 0 periodic.1 x
  rw [zero_add] at inside
  have nonzeroAtY : f y ≠ 0 := sameValue ▸ (show f x ≠ 0 from nonzeroAt)
  exact (squareIntegralArea periodic.2).positiveAt zero_lt_one
    (periodic.2.norm.pow 2).continuousOn (fun t _ => sq_nonneg ‖f t‖)
    (x := y) ⟨inside.1, inside.2.le⟩ (pow_pos (norm_pos_iff.mpr nonzeroAtY) _)

abbrev NonzeroPeriodicSquareIntegralPositive := @exercise_5_2_1_hint

open scoped ComplexConjugate

/-- Pairing a function with itself integrates its squared modulus. -/
theorem continuousInnerSelf (periodic : ContinuousPeriodic f) :
    ContinuousPeriodicInner ⟨f, periodic⟩ ⟨f, periodic⟩ = (squareIntegral f : ℂ) := by
  apply (remark_5_2_4 periodic periodic).unique
  have selfProduct (x : ℝ) : f x * conj (f x) = ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, mul_comm]
  simp only [ComplexArea, remark_5_2_2, ClosedIntervalArea, if_pos zero_le_one,
    selfProduct, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨squareIntegralArea periodic.2, RiemannArea.zero zero_le_one⟩

/-- Lemma 5.2.5(b), PDF 111. The only function whose squared
modulus has zero area is the zero function. -/
theorem lemma_5_2_5_b (periodic : ContinuousPeriodic f) :
    (ContinuousPeriodicInner ⟨f, periodic⟩ ⟨f, periodic⟩).im = 0 ∧
    0 ≤ (ContinuousPeriodicInner ⟨f, periodic⟩ ⟨f, periodic⟩).re ∧
    (ContinuousPeriodicInner ⟨f, periodic⟩ ⟨f, periodic⟩ = 0 ↔ f = 0) := by
  rw [continuousInnerSelf periodic, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_eq_zero]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · exact (RiemannArea.zero zero_le_one).mono (squareIntegralArea periodic.2)
      (fun x _ => sq_nonneg ‖f x‖)
  · intro vanishes
    by_contra nonzero
    exact (exercise_5_2_1_hint periodic nonzero).ne' vanishes
  · rintro rfl
    simp [squareIntegral]

abbrev PeriodicPositiveDefinite := @lemma_5_2_5_b

end Tao.Analysis2.Chapter05
