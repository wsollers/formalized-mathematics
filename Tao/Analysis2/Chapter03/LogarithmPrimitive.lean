import Tao.Analysis2.Chapter03.UniformRiemannLimit
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! In Example 3.6.3 (PDF 68) the logarithmic derivative is used ahead
of the development in §4.5. The argument of the logarithm stays positive. -/

namespace Tao.Analysis2.Chapter03

open Set

theorem p068_l75 {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    (∀ x ∈ Icc 0 r, HasDerivAt (fun t => -Real.log (1-t)) (1/(1-x)) x) ∧
    ClosedIntervalArea (fun x => 1/(1-x)) 0 r (-Real.log (1-r)) := by
  have positive (x : ℝ) (hx : x ∈ Icc 0 r) : 0 < 1-x := sub_pos.mpr (hx.2.trans_lt hr')
  have derivative (x : ℝ) (hx : x ∈ Icc 0 r) :
      HasDerivAt (fun t => -Real.log (1-t)) (1/(1-x)) x := by
    have inner : HasDerivAt (fun t : ℝ => 1-t) (-1) x := (hasDerivAt_id' x).const_sub 1
    simpa only [Pi.neg_def, neg_div, neg_neg] using (inner.log (positive x hx).ne').neg
  have continuous : ContinuousOn (fun x : ℝ => 1/(1-x)) (Icc 0 r) :=
    continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      (fun x hx => (positive x hx).ne')
  refine ⟨derivative, ?_⟩
  rw [ClosedIntervalArea, if_pos hr.le]
  simpa using RiemannArea.ofDerivativeOn hr continuous derivative

abbrev NegativeLogPrimitive := @p068_l75

end Tao.Analysis2.Chapter03
