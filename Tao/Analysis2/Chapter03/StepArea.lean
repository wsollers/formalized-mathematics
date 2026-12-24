import Tao.Analysis2.Chapter03.Pointwise

/-! Example 3.2.6. Ordinary Riemann integration on a closed real interval.
A finite subdivision contributes height times length on its open cells.
The finitely many endpoints form singleton cells, each with area zero. -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Filter Set Topology

/-- A finite calculation of the area of a step function on [a,b]. -/
inductive StepArea (f : ℝ → ℝ) : ℝ → ℝ → ℝ → Prop where
  | constant {a b c : ℝ} (ordered : a ≤ b) (value : ∀ x ∈ Ioo a b, f x = c) :
      StepArea f a b (c * (b - a))
  | join {a b m left right : ℝ} (first : StepArea f a m left) (second : StepArea f m b right) :
      StepArea f a b (left + right)

namespace StepArea

variable {a b m s t : ℝ} {f g : ℝ → ℝ}

lemma ordered (area : StepArea f a b s) : a ≤ b := by
  induction area with
  | constant ordered _ => exact ordered
  | join _ _ first second => exact first.trans second

/-- Insert an extra cut in a subdivision without changing the total area. -/
lemma cut (area : StepArea f a b s) (atCut : m ∈ Icc a b) :
    ∃ u v, StepArea f a m u ∧ StepArea f m b v ∧ u + v = s := by
  induction area with
  | @constant a b c _ value =>
    refine ⟨_, _, constant (c := c) atCut.1 ?_, constant (c := c) atCut.2 ?_, by ring⟩
    · exact fun x inside => value x ⟨inside.1, inside.2.trans_le atCut.2⟩
    · exact fun x inside => value x ⟨atCut.1.trans_lt inside.1, inside.2⟩
  | @join a b k left right first second cutLeft cutRight =>
    rcases le_total m k with before | after
    · obtain ⟨u, v, start, middle, sum⟩ := cutLeft ⟨atCut.1, before⟩
      exact ⟨_, _, start, middle.join second, by rw [← add_assoc, sum]⟩
    · obtain ⟨u, v, middle, last, sum⟩ := cutRight ⟨after, atCut.2⟩
      exact ⟨_, _, first.join middle, last, by rw [add_assoc, sum]⟩

private lemma lowerRectangle (area : StepArea g a b t) {c : ℝ}
    (below : ∀ x ∈ Ioo a b, c ≤ g x) : c * (b - a) ≤ t := by
  induction area with
  | @constant a b d ordered value =>
    rcases ordered.eq_or_lt with equal | strict
    · simp [equal]
    obtain ⟨x, left, right⟩ := exists_between strict
    have height := (below x ⟨left, right⟩).trans_eq (value x ⟨left, right⟩)
    exact mul_le_mul_of_nonneg_right height (sub_nonneg.mpr ordered)
  | @join a b k left right first second boundLeft boundRight =>
    rw [show c * (b - a) = c * (k - a) + c * (b - k) by ring]
    exact add_le_add
      (boundLeft fun x inside => below x ⟨inside.1, inside.2.trans_le second.ordered⟩)
      (boundRight fun x inside => below x ⟨first.ordered.trans_lt inside.1, inside.2⟩)

lemma mono (small : StepArea f a b s) (large : StepArea g a b t)
    (below : ∀ x ∈ Icc a b, f x ≤ g x) : s ≤ t := by
  induction small generalizing t with
  | constant _ value =>
    exact large.lowerRectangle fun x inside =>
      (value x inside).symm.trans_le (below x ⟨inside.1.le, inside.2.le⟩)
  | join first second compareLeft compareRight =>
    obtain ⟨u, v, left, right, total⟩ := large.cut ⟨first.ordered, second.ordered⟩
    rw [← total]
    exact add_le_add
      (compareLeft left fun x inside => below x ⟨inside.1, inside.2.trans second.ordered⟩)
      (compareRight right fun x inside => below x ⟨first.ordered.trans inside.1, inside.2⟩)

end StepArea

/-- The lower and upper Darboux integrals of a bounded function both equal L. -/
structure RiemannArea (f : ℝ → ℝ) (a b L : ℝ) : Prop where
  ordered : a ≤ b
  bounded : ∃ M : ℝ, ∀ x ∈ Icc a b, |f x| ≤ M
  lower : IsLUB {s | ∃ g, StepArea g a b s ∧ ∀ x ∈ Icc a b, g x ≤ f x} L
  upper : IsGLB {t | ∃ g, StepArea g a b t ∧ ∀ x ∈ Icc a b, f x ≤ g x} L

lemma StepArea.riemann {a b L : ℝ} {f : ℝ → ℝ} (area : StepArea f a b L)
    (bounded : ∃ M : ℝ, ∀ x ∈ Icc a b, |f x| ≤ M) : RiemannArea f a b L := by
  refine ⟨area.ordered, bounded, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro _ ⟨_, lower, below⟩
    exact lower.mono area below
  · exact fun _ bound => bound ⟨f, area, fun _ _ => le_rfl⟩
  · rintro _ ⟨_, upper, above⟩
    exact area.mono upper above
  · exact fun _ bound => bound ⟨f, area, fun _ _ => le_rfl⟩

lemma RiemannArea.zero {a b : ℝ} (ordered : a ≤ b) :
    RiemannArea (fun _ => 0) a b 0 := by
  have area : StepArea (fun _ => 0) a b (0 * (b - a)) :=
    .constant ordered fun _ _ => rfl
  rw [zero_mul] at area
  exact area.riemann ⟨0, fun _ _ => (abs_zero.le)⟩

/-- Extend a constant rectangle by zero to the rest of the interval. -/
lemma RiemannArea.rectangle {a b u v : ℝ} (left : a ≤ u) (width : u ≤ v) (right : v ≤ b)
    (height : ℝ) :
    RiemannArea ((Icc u v).indicator (fun _ => height)) a b (height * (v - u)) := by
  let f := (Icc u v).indicator (fun _ => height)
  have before : StepArea f a u (0 * (u - a)) := by
    apply StepArea.constant left
    exact fun x inside => indicator_of_notMem (fun member => inside.2.not_ge member.1) _
  have middle : StepArea f u v (height * (v - u)) := by
    apply StepArea.constant width
    exact fun x inside => indicator_of_mem (show x ∈ Icc u v from ⟨inside.1.le, inside.2.le⟩) _
  have after : StepArea f v b (0 * (b - v)) := by
    apply StepArea.constant right
    exact fun x inside => indicator_of_notMem (fun member => inside.1.not_ge member.2) _
  have area := (before.join middle).join after
  simp only [zero_mul, zero_add, add_zero] at area
  apply area.riemann
  refine ⟨|height|, fun x _ => ?_⟩
  by_cases member : x ∈ Icc u v
  · simp [f, member]
  · simp [f, member, abs_nonneg]

end
end Tao.Analysis2.Chapter03
