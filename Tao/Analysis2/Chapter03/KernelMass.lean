import Tao.Analysis2.Chapter03.PolynomialApproximationIdentity
import Tao.Analysis2.Chapter03.PositiveArea

/-! Exercise 3.8.6(a) (PDF 78). Split the unit integral at −δ and δ,
then compare both tails with the rectangle of height ε. -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Set

variable {a b c A L R ε δ : ℝ} {f g : ℝ → ℝ}

lemma RiemannArea.constant (ordered : a ≤ b) (height : ℝ) :
    RiemannArea (fun _ => height) a b (height * (b - a)) := by
  have step : StepArea (fun _ => height) a b (height * (b - a)) :=
    .constant ordered fun _ _ => rfl
  exact step.riemann ⟨|height|, fun _ _ => le_rfl⟩

/-- Insert a common cut in every lower and upper step approximation. -/
lemma RiemannArea.sumAtCut (whole : RiemannArea f a c A)
    (left : RiemannArea f a b L) (right : RiemannArea f b c R) : L + R = A := by
  have cut : b ∈ Icc a c := ⟨left.ordered, right.ordered⟩
  have start : Icc a b ⊆ Icc a c := Icc_subset_Icc le_rfl right.ordered
  have finish : Icc b c ⊆ Icc a c := Icc_subset_Icc left.ordered le_rfl
  apply le_antisymm
  · apply whole.upper.2
    rintro s ⟨h, step, above⟩
    obtain ⟨u, v, first, second, total⟩ := step.cut cut
    rw [← total]
    exact add_le_add (left.upper.1 ⟨h, first, fun x hx => above x (start hx)⟩)
      (right.upper.1 ⟨h, second, fun x hx => above x (finish hx)⟩)
  · apply whole.lower.2
    rintro s ⟨h, step, below⟩
    obtain ⟨u, v, first, second, total⟩ := step.cut cut
    rw [← total]
    exact add_le_add (left.lower.1 ⟨h, first, fun x hx => below x (start hx)⟩)
      (right.lower.1 ⟨h, second, fun x hx => below x (finish hx)⟩)

lemma splitAreaAtRadius (continuous : Continuous f) (whole : RiemannArea f (-1) 1 A)
    (positive : 0 < δ) (small : δ < 1) :
    ∃ l m r, RiemannArea f (-1) (-δ) l ∧ RiemannArea f (-δ) δ m ∧
      RiemannArea f δ 1 r ∧ l + m + r = A := by
  have part {a b : ℝ} (ordered : a ≤ b) : ∃ s, RiemannArea f a b s := by
    obtain ⟨s, area⟩ := continuousIntervalArea (continuous.continuousOn (s := Icc a b))
    rw [ClosedIntervalArea, if_pos ordered] at area
    exact ⟨s, area⟩
  obtain ⟨l, left⟩ := part (neg_le_neg small.le)
  obtain ⟨m, middle⟩ := part (show -δ ≤ δ by linarith)
  obtain ⟨r, right⟩ := part small.le
  obtain ⟨s, first⟩ := part (left.ordered.trans middle.ordered)
  refine ⟨l, m, r, left, middle, right, ?_⟩
  rw [first.sumAtCut left middle, whole.sumAtCut first right]

theorem exercise_3_8_6_a (hg : ApproximationToIdentity ε δ g) :
    ∃ m, RiemannArea g (-δ) δ m ∧ 1 - 2*ε ≤ m ∧ m ≤ 1 := by
  obtain ⟨hε, hδ, small, support, nonneg, continuous, unit, tail⟩ := hg
  have whole := (compactAreaOn continuous support).mp unit
  rw [ClosedIntervalArea, if_pos (by norm_num : (-1 : ℝ) ≤ 1)] at whole
  obtain ⟨l, m, r, left, middle, right, total⟩ :=
    splitAreaAtRadius continuous whole hδ small
  have leftInside : Icc (-1) (-δ) ⊆ Icc (-1) 1 := Icc_subset_Icc le_rfl (by linarith)
  have rightInside : Icc δ 1 ⊆ Icc (-1) 1 := Icc_subset_Icc (by linarith) le_rfl
  refine ⟨m, middle, ?_, ?_⟩
  · have leftBound := left.mono (.constant left.ordered ε) fun y hy =>
      (le_abs_self _).trans (tail y (by linarith [hy.2, neg_le_abs y])
        (abs_le.mpr (leftInside hy)))
    have rightBound := right.mono (.constant right.ordered ε) fun y hy =>
      (le_abs_self _).trans (tail y (hy.1.trans (le_abs_self _))
        (abs_le.mpr (rightInside hy)))
    linarith [mul_pos hε hδ]
  · have leftNonneg := (RiemannArea.zero left.ordered).mono left fun y hy =>
      nonneg y (leftInside hy)
    have rightNonneg := (RiemannArea.zero right.ordered).mono right fun y hy =>
      nonneg y (rightInside hy)
    linarith

abbrev KernelMassNearZero := @exercise_3_8_6_a

end

end Tao.Analysis2.Chapter03
