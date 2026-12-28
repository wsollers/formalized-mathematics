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

end Tao.Analysis2.Chapter05
