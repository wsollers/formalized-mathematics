import Bruckner.ElementaryRealAnalysis.Chapter05.Limits

/-! §5.1.1. Explicit radii for affine functions and squares, including
Exercises 5.1.1–4. The estimates also hold at the center. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set Filter
open scoped Topology

private theorem fromEstimate {f : ℝ → ℝ} {x L : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ y : ℝ, |y - x| < δ → |f y - L| < ε) :
    Tendsto f (𝓝[≠] x) (𝓝 L) := by
  have hx : x ∈ derivedSet (Set.univ : Set ℝ) := by
    rw [Chapter04.example_4_6_4]
    exact mem_univ _
  rw [compl_eq_univ_sdiff, definition_5_1 hx]
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := h ε hε
  exact ⟨δ, hδ, fun y _ _ => hbound y⟩

theorem p288_l08 {a c ε : ℝ} (hε : 0 < ε) (ha : a ≠ 0) (hac : |a| < |c|) :
    0 < ε / |c| ∧ ε / |c| < ε / |a| := by
  have h := abs_pos.mpr ha
  exact ⟨div_pos hε (h.trans hac), div_lt_div_of_pos_left hε h hac⟩

abbrev SteeperSlopeSmallerRadius := @p288_l08

theorem p288_l16 (a b x y : ℝ) :
    |(a * y + b) - (a * x + b)| = |a| * |y - x| := by
  rw [show a * y + b - (a * x + b) = a * (y - x) by ring, abs_mul]

abbrev AffineAbsoluteError := p288_l16

theorem example_5_2 (a b x : ℝ) :
    Tendsto (fun y => a * y + b) (𝓝[≠] x) (𝓝 (a * x + b)) := by
  apply fromEstimate
  intro ε hε
  by_cases ha : a = 0
  · exact ⟨1, one_pos, fun y _ => by simpa [ha] using hε⟩
  · have hp := abs_pos.mpr ha
    refine ⟨ε / |a|, div_pos hε hp, fun y hy => ?_⟩
    rw [p288_l16, mul_comm]
    exact (lt_div_iff₀ hp).mp hy

abbrev AffineLimitByEpsilonDelta := example_5_2

theorem p288_l10 : Tendsto (fun y : ℝ => 10 * y - 11) (𝓝[≠] 5) (𝓝 39) := by
  apply fromEstimate
  intro ε hε
  refine ⟨ε / 10, by positivity, fun y hy => ?_⟩
  rw [show 10 * y - 11 - 39 = 10 * (y - 5) by ring, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 10)]
  linarith

abbrev TenTimesMinusElevenAtFive := p288_l10

theorem p289_l19 {x y ε : ℝ} (h : |y - x| < min (ε / (1 + 2 * |x|)) 1) :
    |y + x| < 1 + 2 * |x| ∧ |y ^ 2 - x ^ 2| < ε := by
  obtain ⟨hε, h₁⟩ := lt_min_iff.mp h
  have hsum : |y + x| < 1 + 2 * |x| := by
    calc
      _ = |(y - x) + x + x| := by rw [sub_add_cancel]
      _ ≤ |(y - x) + x| + |x| := abs_add_le _ _
      _ < _ := by linarith [abs_add_le (y - x) x]
  refine ⟨hsum, ?_⟩
  rw [show y ^ 2 - x ^ 2 = (y - x) * (y + x) by ring, abs_mul]
  exact (mul_le_mul_of_nonneg_left hsum.le (abs_nonneg _)).trans_lt
    ((lt_div_iff₀ (by positivity : 0 < 1 + 2 * |x|)).mp hε)

abbrev SquareErrorOnUnitNeighborhood := @p289_l19

theorem example_5_3 (x : ℝ) :
    Tendsto (fun y : ℝ => y ^ 2) (𝓝[≠] x) (𝓝 (x ^ 2)) := by
  apply fromEstimate
  intro ε hε
  exact ⟨min (ε / (1 + 2 * |x|)) 1, lt_min (by positivity) one_pos,
    fun _ hy => (p289_l19 hy).2⟩

abbrev SquareLimitByEpsilonDelta := example_5_3

theorem p289_l32 :
    (∀ ε y : ℝ, |y - 3| < min (ε / 7) 1 → |y + 3| < 7 ∧ |y ^ 2 - 9| < ε) ∧
      Tendsto (fun y : ℝ => y ^ 2) (𝓝[≠] 3) (𝓝 9) := by
  constructor
  · intro ε y
    have h := @p289_l19 3 y ε
    norm_num at h
    exact fun hy => h (lt_min_iff.mp hy).1 (lt_min_iff.mp hy).2
  · simpa only [show (3 : ℝ) ^ 2 = 9 by norm_num] using example_5_3 3

abbrev SquareAtThreeWithExplicitRadius := p289_l32

theorem exercise_5_1_1 (x : ℝ) :
    Tendsto (fun y => 4 - 12 * y) (𝓝[≠] x) (𝓝 (4 - 12 * x)) := by
  simpa only [sub_eq_add_neg, neg_mul, add_comm] using example_5_2 (-12) 4 x

abbrev FourMinusTwelveTimesLimitByEpsilonDelta := exercise_5_1_1

theorem exercise_5_1_2 (a b x : ℝ) :
    Tendsto (fun y => a * y + b) (𝓝[≠] x) (𝓝 (a * x + b)) := by
  exact example_5_2 a b x

abbrev GeneralAffineLimitExercise := exercise_5_1_2

theorem exercise_5_1_3 :
    Tendsto (fun y : ℝ => y ^ 2) (𝓝[≠] (-4)) (𝓝 16) := by
  simpa only [show (-4 : ℝ) ^ 2 = 16 by norm_num] using example_5_3 (-4)

abbrev SquareLimitAtNegativeFour := exercise_5_1_3

theorem exercise_5_1_4 (x : ℝ) :
    Tendsto (fun y : ℝ => y ^ 2) (𝓝[≠] x) (𝓝 (x ^ 2)) := by
  exact example_5_3 x

abbrev GeneralSquareLimitExercise := exercise_5_1_4

end Bruckner.ElementaryRealAnalysis.Chapter05
