import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Section 1.10: absolute values and the metric on the real line. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter01

open Set Filter
open scoped Topology

theorem definition_1_16 (x : ℝ) : |x| = if 0 ≤ x then x else -x := by
  split
  · exact abs_of_nonneg ‹0 ≤ x›
  · exact abs_of_neg (lt_of_not_ge ‹¬0 ≤ x›)

abbrev PiecewiseAbsoluteValue := definition_1_16

theorem definition_1_18 (x y : ℝ) : dist x y = |x - y| := by
  exact Real.dist_eq x y

abbrev RealDistanceAsAbsoluteDifference := definition_1_18

theorem p044_l15 (x y : ℝ) : dist x y = if y ≤ x then x - y else y - x := by
  simp only [definition_1_18, definition_1_16, sub_nonneg, neg_sub]

abbrev RealDistanceByOrder := p044_l15

theorem p044_l16 : dist (3 : ℝ) (-4) = 7 := by
  norm_num [definition_1_18]

abbrev DistanceThreeToNegativeFour := p044_l16

theorem p044_l29 : |Real.pi - Real.sqrt 10| = Real.sqrt 10 - Real.pi := by
  have h : Real.pi < Real.sqrt 10 :=
    Real.pi_lt_d2.trans (Real.lt_sqrt_of_sq_lt (by norm_num))
  rw [abs_of_neg (sub_neg.mpr h), neg_sub]

abbrev AbsolutePiMinusRootTen := p044_l29

theorem p044_l17 : dist Real.pi (Real.sqrt 10) = Real.sqrt 10 - Real.pi := by
  rw [definition_1_18, p044_l29]

abbrev DistancePiToRootTen := p044_l17

theorem theorem_1_17_1 (x : ℝ) : -|x| ≤ x ∧ x ≤ |x| := by
  exact ⟨neg_abs_le x, le_abs_self x⟩

abbrev AbsoluteValueBounds := theorem_1_17_1

theorem theorem_1_17_2 (x y : ℝ) : |x * y| = |x| * |y| := by
  exact abs_mul x y

abbrev AbsoluteValueOfProduct := theorem_1_17_2

theorem theorem_1_17_3 (x y : ℝ) : |x + y| ≤ |x| + |y| := by
  exact abs_add_le x y

abbrev AbsoluteValueTriangle := theorem_1_17_3

theorem theorem_1_17_4 (x y : ℝ) :
    |x| - |y| ≤ |x - y| ∧ |y| - |x| ≤ |x - y| := by
  exact ⟨abs_sub_abs_le_abs_sub x y,
    (abs_sub_abs_le_abs_sub y x).trans_eq (abs_sub_comm y x)⟩

abbrev TwoReverseTriangleBounds := theorem_1_17_4

theorem p045_l16 (x : ℕ → ℝ) (c : ℝ) :
    Tendsto (fun n : ℕ => x (n + 1)) atTop (𝓝 c) ↔
      Tendsto (fun n : ℕ => |x (n + 1) - c|) atTop (𝓝 0) := by
  exact tendsto_iff_dist_tendsto_zero

abbrev ApproachByShrinkingDistance := p045_l16

theorem p045_l24 (x y : ℝ) : 0 ≤ dist x y := by
  exact dist_nonneg

abbrev RealDistanceNonnegative := p045_l24

theorem p046_l04 (x y : ℝ) : dist x y = 0 ↔ x = y := by
  exact dist_eq_zero

abbrev RealDistanceZeroIffEqual := p046_l04

theorem p046_l05 (x y : ℝ) : 0 < dist x y ↔ x ≠ y := by
  exact dist_pos

abbrev RealDistancePositiveIffDistinct := p046_l05

theorem p046_l06 (x y : ℝ) : dist x y = dist y x := by
  exact dist_comm x y

abbrev RealDistanceSymmetry := p046_l06

theorem p046_l08 (x y z : ℝ) : dist x y ≤ dist x z + dist z y := by
  exact dist_triangle x z y

abbrev RealDistanceTriangle := p046_l08

theorem p046_l15 (a : ℝ) : 0 ≤ |a| := by
  exact abs_nonneg a

abbrev RealAbsoluteValueNonnegative := p046_l15

theorem p046_l16 (a : ℝ) : |a| = 0 ↔ a = 0 := by
  exact abs_eq_zero

abbrev RealAbsoluteValueZeroIffZero := p046_l16

theorem p046_l17 (a : ℝ) : |a| = |-a| := by
  exact (abs_neg a).symm

abbrev RealAbsoluteValueEven := p046_l17

theorem p046_l18 (a b : ℝ) : |a + b| ≤ |a| + |b| := by
  exact theorem_1_17_3 a b

abbrev TriangleInAbsoluteValues := p046_l18

theorem exercise_1_10_1 (x : ℝ) : |x| = max x (-x) := by
  exact abs_eq_max_neg

abbrev AbsoluteValueAsMaximum := exercise_1_10_1

theorem exercise_1_10_2 (x y : ℝ) :
    max x y = |x - y| / 2 + (x + y) / 2 ∧
    min x y = (x + y) / 2 - |x - y| / 2 := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    constructor <;> ring
  · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    constructor <;> ring

abbrev MaximumAndMinimumViaAbsoluteValue := exercise_1_10_2

theorem exercise_1_10_3 (x a ε : ℝ) : |x - a| < ε ↔ a - ε < x ∧ x < a + ε := by
  change x ∈ Metric.ball a ε ↔ x ∈ Ioo (a - ε) (a + ε)
  rw [Real.ball_eq_Ioo]

abbrev AbsoluteDifferenceInterval := exercise_1_10_3

theorem exercise_1_10_4 (a b x y : ℝ) (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) :
    |x - y| < b - a := by
  exact abs_sub_lt_iff.mpr ⟨sub_lt_sub hx.2 hy.1, sub_lt_sub hy.2 hx.1⟩

abbrev DistanceLessThanIntervalLength := exercise_1_10_4

theorem exercise_1_10_5 (x y : ℝ) : |(|x| - |y|)| ≤ |x - y| := by
  have bound (a b : ℝ) : |a| - |b| ≤ |a - b| := by
    apply sub_le_iff_le_add.mpr
    simpa only [sub_add_cancel] using theorem_1_17_3 (a - b) b
  exact abs_sub_le_iff.mpr ⟨bound x y, (bound y x).trans_eq (abs_sub_comm y x)⟩

abbrev ReverseTriangleFromTriangle := exercise_1_10_5

theorem exercise_1_10_6 (x y : ℝ) :
    |x + y| = |x| + |y| ↔ (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0) := by
  exact abs_add_eq_add_abs_iff x y

abbrev TriangleEqualityBySigns := exercise_1_10_6

theorem exercise_1_10_7 (x y z : ℝ) :
    |x - y| + |y - z| = |x - z| ↔ (y ≤ x ∧ z ≤ y) ∨ (x ≤ y ∧ y ≤ z) := by
  rw [eq_comm, ← sub_add_sub_cancel x y z, exercise_1_10_6]
  simp only [sub_nonneg, sub_nonpos]

abbrev TriangleEqualityByBetweenness := exercise_1_10_7

theorem exercise_1_10_8 (x : ℕ → ℝ) (n : ℕ) :
    |∑ i ∈ Finset.range n, x (i + 1)| ≤ ∑ i ∈ Finset.range n, |x (i + 1)| := by
  exact Finset.abs_sum_le_sum_abs (fun i => x (i + 1)) (Finset.range n)

abbrev TriangleForFiniteSums := exercise_1_10_8

theorem exercise_1_10_9_bounds (E : Set ℝ) :
    (BddAbove (abs '' E) ↔ BddBelow E ∧ BddAbove E) ∧
    (E.Nonempty → ∃ c, IsGLB (abs '' E) c ∧ 0 ≤ c) := by
  constructor
  · constructor
    · rintro ⟨u, hu⟩
      refine ⟨⟨-u, ?_⟩, ⟨u, ?_⟩⟩
      · intro x hx
        exact (abs_le.mp (hu (mem_image_of_mem abs hx))).1
      · intro x hx
        exact (abs_le.mp (hu (mem_image_of_mem abs hx))).2
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      refine ⟨max (-a) b, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      rw [exercise_1_10_1]
      exact max_le ((hb hx).trans (le_max_right _ _))
        ((neg_le_neg (ha hx)).trans (le_max_left _ _))
  · intro hne
    have hl : (0 : ℝ) ∈ lowerBounds (abs '' E) := by
      rintro _ ⟨x, _, rfl⟩
      exact abs_nonneg x
    have hc := isGLB_csInf (hne.image abs) ⟨0, hl⟩
    exact ⟨_, hc, hc.2 hl⟩

abbrev BoundednessOfAbsoluteImage := exercise_1_10_9_bounds

theorem exercise_1_10_9 (E : Set ℝ) (a b : ℝ) (ha : IsGLB E a) (hb : IsLUB E b) :
    IsLUB (abs '' E) (max (-a) b) ∧
      ∃ c, IsGLB (abs '' E) c ∧ max 0 (max a (-b)) ≤ c ∧ c ≤ min |a| |b| := by
  constructor
  · constructor
    · rintro _ ⟨x, hx, rfl⟩
      rw [exercise_1_10_1]
      exact max_le ((hb.1 hx).trans (le_max_right _ _))
        ((neg_le_neg (ha.1 hx)).trans (le_max_left _ _))
    · intro u hu
      apply max_le
      · apply neg_le.mpr
        apply ha.2
        intro x hx
        exact (neg_le_neg (hu (mem_image_of_mem abs hx))).trans (neg_abs_le x)
      · apply hb.2
        intro x hx
        exact (le_abs_self x).trans (hu (mem_image_of_mem abs hx))
  · have hlow : max 0 (max a (-b)) ∈ lowerBounds (abs '' E) := by
      rintro _ ⟨x, hx, rfl⟩
      exact max_le (abs_nonneg x) (max_le ((ha.1 hx).trans (le_abs_self x))
        ((neg_le_neg (hb.1 hx)).trans (neg_le_abs x)))
    obtain ⟨c, hc, _⟩ := (exercise_1_10_9_bounds E).2 hb.nonempty
    refine ⟨c, hc, hc.2 hlow, le_min ?_ ?_⟩
    · by_contra! h
      obtain ⟨x, hx, hax, hx'⟩ :=
        ha.exists_between (show a < a + (c - |a|) by linarith)
      have ht := abs_sub_abs_le_abs_sub x a
      rw [abs_of_nonneg (sub_nonneg.mpr hax)] at ht
      linarith [hc.1 (mem_image_of_mem abs hx)]
    · by_contra! h
      obtain ⟨x, hx, hx', hxb⟩ :=
        hb.exists_between (show b - (c - |b|) < b by linarith)
      have ht := abs_sub_abs_le_abs_sub x b
      rw [abs_of_nonpos (sub_nonpos.mpr hxb)] at ht
      linarith [hc.1 (mem_image_of_mem abs hx)]

abbrev ExtremesOfAbsoluteImage := exercise_1_10_9

theorem exercise_1_10_10 :
    IsGLB {x : ℝ | |2 * x + Real.pi| < Real.sqrt 2} ((-Real.sqrt 2 - Real.pi) / 2) ∧
    IsLUB {x : ℝ | |2 * x + Real.pi| < Real.sqrt 2} ((Real.sqrt 2 - Real.pi) / 2) := by
  have h : {x : ℝ | |2 * x + Real.pi| < Real.sqrt 2} =
      Ioo ((-Real.sqrt 2 - Real.pi) / 2) ((Real.sqrt 2 - Real.pi) / 2) := by
    apply Set.ext
    intro x
    rw [mem_setOf_eq, mem_Ioo, abs_lt]
    constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith
  have hlt : (-Real.sqrt 2 - Real.pi) / 2 < (Real.sqrt 2 - Real.pi) / 2 := by
    linarith [Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)]
  rw [h]
  exact ⟨isGLB_Ioo hlt, isLUB_Ioo hlt⟩

abbrev EndpointsOfShiftedRootTwoInterval := exercise_1_10_10

end Bruckner.ElementaryRealAnalysis.Chapter01
