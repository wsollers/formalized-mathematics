import Tao.Analysis2.Chapter03.StepArea

/-! A continuous nonnegative function on a proper interval with a
positive value dominates a rectangle of positive area. -/

namespace Tao.Analysis2.Chapter03

open Set

variable {a b A B x : ℝ} {f g : ℝ → ℝ}

lemma RiemannArea.mono (first : RiemannArea f a b A) (second : RiemannArea g a b B)
    (below : ∀ y ∈ Icc a b, f y ≤ g y) : A ≤ B := by
  apply first.lower.2
  rintro s ⟨step, area, lower⟩
  exact second.lower.1 ⟨step, area, fun y hy => (lower y hy).trans (below y hy)⟩

lemma RiemannArea.positiveAt (area : RiemannArea f a b A) (proper : a < b)
    (continuous : ContinuousOn f (Icc a b)) (nonnegative : ∀ y ∈ Icc a b, 0 ≤ f y)
    (hx : x ∈ Icc a b) (positive : 0 < f x) : 0 < A := by
  obtain ⟨δ, radius, close⟩ := Metric.continuousWithinAt_iff.mp
    (continuous x hx) _ (half_pos positive)
  let left := max a (x - δ/2)
  let right := min b (x + δ/2)
  have width : left < right := by
    apply max_lt
    · exact lt_min proper (by linarith [hx.1])
    · exact lt_min (by linarith [hx.2]) (by linarith)
  have rectangle := RiemannArea.rectangle (a := a) (b := b)
    (le_max_left _ _) width.le (min_le_left _ _) (f x/2)
  apply lt_of_lt_of_le (mul_pos (half_pos positive) (sub_pos.mpr width))
  apply rectangle.mono area
  intro y hy
  by_cases inside : y ∈ Icc left right
  · rw [indicator_of_mem inside]
    have near : dist y x < δ := by
      rw [Real.dist_eq, abs_lt]
      have lower : x - δ/2 ≤ y := (le_max_right _ _).trans inside.1
      have upper : y ≤ x + δ/2 := inside.2.trans (min_le_right _ _)
      constructor <;> linarith
    have estimate := close hy near
    rw [Real.dist_eq, abs_lt] at estimate
    linarith [estimate.1]
  · rw [indicator_of_notMem inside]
    exact nonnegative y hy

end Tao.Analysis2.Chapter03
