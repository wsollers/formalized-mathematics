import Tao.Analysis2.Chapter05.ComplexArea
import Tao.Analysis2.Chapter03.DerivativeComparison

/-! Remark 5.2.2 (PDF 110), both fundamental theorems. Cut the area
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

/-- On each open cell the mean value theorem compares a step height
with the slope of the primitive. The increments telescope at a cut. -/
private lemma encloseIncrement {g d F : ℝ → ℝ} {s : ℝ} (step : StepArea g a b s)
    (derivative : ∀ x ∈ Icc a b, HasDerivWithinAt F (d x) (Icc a b) x) :
    ((∀ x ∈ Icc a b, g x ≤ d x) → s ≤ F b - F a) ∧
    ((∀ x ∈ Icc a b, d x ≤ g x) → F b - F a ≤ s) := by
  induction step with
  | @constant a b height ordered value =>
    rcases ordered.eq_or_lt with equal | proper
    · simp [equal]
    obtain ⟨x, inside, slope⟩ := exists_hasDerivAt_eq_slope F d proper
      (fun x hx => (derivative x hx).continuousWithinAt)
      (fun x hx => (derivative x ⟨hx.1.le, hx.2.le⟩).hasDerivAt
        (Icc_mem_nhds hx.1 hx.2))
    have member : x ∈ Icc a b := ⟨inside.1.le, inside.2.le⟩
    rw [← (eq_div_iff (sub_pos.mpr proper).ne').mp slope, ← value x inside]
    exact ⟨fun below => mul_le_mul_of_nonneg_right (below x member) (sub_nonneg.mpr ordered),
      fun above => mul_le_mul_of_nonneg_right (above x member) (sub_nonneg.mpr ordered)⟩
  | @join a b m left right first second compareFirst compareSecond =>
    have start : Icc a m ⊆ Icc a b := Icc_subset_Icc le_rfl second.ordered
    have finish : Icc m b ⊆ Icc a b := Icc_subset_Icc first.ordered le_rfl
    have before := compareFirst fun x hx => (derivative x (start hx)).mono start
    have after := compareSecond fun x hx => (derivative x (finish hx)).mono finish
    rw [show F b - F a = F m - F a + (F b - F m) by ring]
    exact ⟨fun below => add_le_add (before.1 fun x hx => below x (start hx))
      (after.1 fun x hx => below x (finish hx)),
      fun above => add_le_add (before.2 fun x hx => above x (start hx))
        (after.2 fun x hx => above x (finish hx))⟩

/-- Riemann integrability of the derivative suffices for the endpoint formula. -/
theorem componentEndDifference {d F : ℝ → ℝ} {s : ℝ} (ordered : a ≤ b)
    (area : ClosedIntervalArea d a b s) (primitive : IntervalPrimitive a b d F) :
    s = F b - F a := by
  rw [ClosedIntervalArea, if_pos ordered] at area
  have derivative := fun x hx => (primitive x hx).2
  apply le_antisymm
  · apply area.lower.2
    rintro t ⟨g, step, below⟩
    exact (encloseIncrement step derivative).1 below
  · apply area.upper.2
    rintro t ⟨g, step, above⟩
    exact (encloseIncrement step derivative).2 above

theorem p110_l36_fundamental {F : ℝ → ℂ} (ordered : a ≤ b) (area : ComplexArea a b f u)
    (primitive : ComplexIntervalPrimitive a b f F) : u = F b - F a :=
  Complex.ext (componentEndDifference ordered area.1 primitive.1)
    (componentEndDifference ordered area.2 primitive.2)

abbrev ComplexFundamentalTheorem := @p110_l36_fundamental

end Tao.Analysis2.Chapter05
