import Zorich.MathematicalAnalysis2.Chapter10.CycloidArchComparison

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Real

-- PDF 111:28–30. Positivity of the two prescribed coordinates
-- forces positive scale and forward traversal for every solution.
theorem cycloidCandidatePositive {x y b u : ℝ} (down : 0 < x) (across : 0 < y)
    (endpoint : descentCycloid b u = (x, y)) : 0 < b ∧ 0 < u := by
  simp only [descentCycloid, Prod.mk.injEq] at endpoint
  have positive : 0 < b := by
    by_contra! nonpositive
    have depth := mul_nonpos_of_nonpos_of_nonneg nonpositive (sub_nonneg.mpr (cos_le_one u))
    exact down.not_ge (endpoint.1 ▸ depth)
  refine ⟨positive, ?_⟩
  by_contra! backward
  have displacement := mul_nonpos_of_nonneg_of_nonpos positive.le (sub_nonpos.mpr (le_sin backward))
  exact across.not_ge (endpoint.2 ▸ displacement)

-- Before the first return to zero depth the horizontal
-- displacement per unit scale is less than 2π. Afterwards
-- it is at least 2π. Thus the first arch needs the larger scale.
theorem firstArchLargerScale {x y a b t u : ℝ} (scale : 0 < a)
    (early : t < 2 * π) (late : 2 * π ≤ u)
    (first : descentCycloid a t = (x, y)) (second : descentCycloid b u = (x, y)) : b < a := by
  have before := sin_lt (sub_pos.mpr early)
  rw [sin_two_pi_sub] at before
  have after := sin_le (sub_nonneg.mpr late)
  rw [sin_sub_two_pi] at after
  have firstY : a * (t - sin t) = y := congrArg Prod.snd first
  have secondY : b * (u - sin u) = y := congrArg Prod.snd second
  have positive : 0 < u - sin u := by linarith [pi_pos]
  apply (mul_lt_mul_iff_left₀ positive).mp
  rw [secondY, ← firstY]
  exact mul_lt_mul_of_pos_left (by linarith) scale

-- Among all parameters and scales in (10.92) that reach P₁,
-- the first arch gives the largest scale and strictly shortest
-- transit time. This compares the cycloids, without assuming
-- that every arc can be expressed as a single depth graph.
theorem p111_l28 {g x y : ℝ} (gravity : 0 < g) (down : 0 < x) (across : 0 < y) :
    ∃ a : ℝ, 0 < a ∧ ∃ t ∈ Ioo 0 (2 * π), descentCycloid a t = (x, y) ∧
      ∀ b u : ℝ, descentCycloid b u = (x, y) →
        (a = b ∧ t = u) ∨ (b < a ∧ cycloidTransitTime g a t < cycloidTransitTime g b u) := by
  obtain ⟨t, early, a, firstScale, first⟩ := firstArchCandidate down across
  refine ⟨a, firstScale, t, early, first, fun b u second => ?_⟩
  obtain ⟨secondScale, forward⟩ := cycloidCandidatePositive down across second
  rcases lt_or_ge u (2 * π) with same | late
  · exact Or.inl (firstArchUnique down early ⟨forward, same⟩ first second)
  exact Or.inr ⟨firstArchLargerScale firstScale early.2 late first second,
    firstArchFaster gravity down firstScale secondScale early late first second⟩

abbrev FastestCycloidHasLargestScale := @p111_l28

end
end Zorich.MathematicalAnalysis2.Chapter10
