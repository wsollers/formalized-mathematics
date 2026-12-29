import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exercise 5.2.3, PDF 112–113. A tent of radius r centered at 1/2
has mean r and peak one. Solve for the offset and slope of the
squared profile to obtain prescribed norms A and B. -/

namespace Tao.Analysis2.Chapter05

structure TentFits (z r : ℝ) : Prop where
  positive : 0 < r
  left : r ≤ z
  right : z + r ≤ 1

/-- Choose the radius so that the contribution r B² is half of A².
The slope is positive in the strict case and zero for A = B. -/
theorem exercise_5_2_3_hint {A B : ℝ} (positive : 0 < A) (ordered : A ≤ B) :
    ∃ r c d : ℝ, TentFits (1/2) r ∧ 0 < c ∧ 0 ≤ d ∧ (A < B → 0 < d) ∧
      c + d * r = A ^ 2 ∧ c + d = B ^ 2 := by
  have upperPositive := positive.trans_le ordered
  have squares := pow_le_pow_left₀ positive.le ordered 2
  let r := A ^ 2 / (2 * B ^ 2)
  have radiusPositive : 0 < r := by unfold r; positivity
  have radiusBound : r ≤ 1 / 2 := by
    unfold r
    rw [div_le_iff₀ (show (0 : ℝ) < 2 * B ^ 2 by positivity)]
    linarith
  have denominator : 0 < 1 - r := by linarith
  have contribution : r * B ^ 2 = A ^ 2 / 2 := by unfold r; field_simp
  refine ⟨r, (A ^ 2 - r * B ^ 2) / (1 - r), (B ^ 2 - A ^ 2) / (1 - r),
    ⟨radiusPositive, radiusBound, by linarith⟩,
    div_pos (by linarith [sq_pos_of_pos positive]) denominator,
    div_nonneg (sub_nonneg.mpr squares) denominator.le,
    fun strict => div_pos (by nlinarith) denominator, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring

abbrev ChooseTentProfileParameters := @exercise_5_2_3_hint

end Tao.Analysis2.Chapter05
