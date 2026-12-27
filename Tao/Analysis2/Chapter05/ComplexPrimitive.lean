import Tao.Analysis2.Chapter05.ComplexArea
import Tao.Analysis2.Chapter03.DerivativeComparison

/-! Remark 5.2.2 (PDF 110), first fundamental theorem. Cut the area
at the earlier of two arguments and differentiate the increment.
Apply this argument to each component of the complex function. -/

namespace Tao.Analysis2.Chapter05

open Chapter03 Set

variable {a b : ℝ} {f : ℝ → ℂ} {u : ℂ}

def ComplexIntervalPrimitive (a b : ℝ) (f F : ℝ → ℂ) : Prop :=
  IntervalPrimitive a b (fun x => (f x).re) (fun x => (F x).re) ∧
  IntervalPrimitive a b (fun x => (f x).im) (fun x => (F x).im)

private theorem componentPrimitive {g : ℝ → ℝ} (proper : a < b)
    (continuous : ContinuousOn g (Icc a b)) :
    IntervalPrimitive a b g (fun x => lowerDarboux g a x) ∧
      ∀ x ∈ Icc a b, ClosedIntervalArea g a x (lowerDarboux g a x) := by
  have part {x y : ℝ} (left : a ≤ x) (right : y ≤ b) (ordered : x ≤ y) :
      RiemannArea g x y (lowerDarboux g x y) := by
    obtain ⟨s, area⟩ := continuousIntervalArea (continuous.mono (Icc_subset_Icc left right))
    rw [ClosedIntervalArea, if_pos ordered] at area
    rw [(darbouxBounds ordered area.bounded).1.unique area.lower]
    exact area
  have increments : IncrementAreas a b g (fun x => lowerDarboux g a x) := by
    intro x hx y hy ordered
    have start := part le_rfl hx.2 hx.1
    have finish := part hx.1 hy.2 ordered
    have entire := part le_rfl hy.2 hy.1
    change RiemannArea g x y (lowerDarboux g a y - lowerDarboux g a x)
    rw [← entire.sumAtCut start finish, add_sub_cancel_left]
    exact finish
  refine ⟨fun x hx => ⟨segmentAccumulation proper hx, increments.derivative hx (continuous x hx)⟩,
    fun x hx => ?_⟩
  rw [ClosedIntervalArea, if_pos hx.1]
  exact part le_rfl hx.2 hx.1

/-- Continuity on the given interval suffices, including at its endpoints. -/
theorem primitiveWithAreas (proper : a < b) (continuous : ContinuousOn f (Icc a b)) :
    ∃ P, ComplexIntervalPrimitive a b f P ∧ ∀ x ∈ Icc a b, ComplexArea a x f (P x) := by
  obtain ⟨realDerivative, realAreas⟩ := componentPrimitive proper
    (Complex.continuous_re.comp_continuousOn continuous)
  obtain ⟨imaginaryDerivative, imaginaryAreas⟩ := componentPrimitive proper
    (Complex.continuous_im.comp_continuousOn continuous)
  let P (x : ℝ) : ℂ :=
    ⟨lowerDarboux (fun t => (f t).re) a x, lowerDarboux (fun t => (f t).im) a x⟩
  exact ⟨P, ⟨realDerivative, imaginaryDerivative⟩, fun x hx => ⟨realAreas x hx, imaginaryAreas x hx⟩⟩

theorem p110_l36_primitive (proper : a < b) (whole : ComplexArea a b f u)
    (continuous : ContinuousOn f (Icc a b)) :
    ∃ P, ComplexIntervalPrimitive a b f P ∧
      (∀ x ∈ Icc a b, complexDarbouxIntegral a x f = P x) ∧ P b = u := by
  obtain ⟨P, derivative, areas⟩ := primitiveWithAreas proper continuous
  exact ⟨P, derivative, fun x hx => (areas x hx).value,
    (areas b (right_mem_Icc.mpr proper.le)).unique whole⟩

abbrev ComplexPrimitiveByIntegration := @p110_l36_primitive

end Tao.Analysis2.Chapter05
