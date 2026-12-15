import Bartle.RealAnalysis.Chapter02.Absolute

/-! §2.2. Exact loci, including all boundary segments of the requested sketches. -/
namespace Bartle.RealAnalysis.Chapter02
noncomputable section
open Set Metric

theorem exercise_2_2_1_a (a : ℝ) : |a| = Real.sqrt (a^2) := (Real.sqrt_sq_eq_abs a).symm

theorem hint_2_2_1_b (b : ℝ) (_h : b ≠ 0) : |1/b| = 1/|b| := by rw [abs_div,abs_one]

theorem exercise_2_2_1_b (a b : ℝ) (_h : b ≠ 0) : |a/b| = |a|/|b| := abs_div _ _

theorem exercise_2_2_2 (a b : ℝ) : |a+b| = |a|+|b| ↔ 0 ≤ a*b := by
  have hs := sq_abs (a+b)
  have ha := sq_abs a
  have hb := sq_abs b
  constructor
  · intro e
    rw [e] at hs
    nlinarith [mul_nonneg (abs_nonneg a) (abs_nonneg b)]
  · intro h
    have he : |a| * |b| = a*b := (abs_mul a b).symm.trans (abs_of_nonneg h)
    have ht := theorem_2_2_3 a b
    nlinarith [abs_nonneg (a+b)]

theorem p043_l50 (a b : ℝ) : 0 ≤ a*b ↔ 0 ≤ a ∧ 0 ≤ b ∨ a ≤ 0 ∧ b ≤ 0 := by
  rw [← not_lt,mul_neg_iff]; grind

theorem exercise_2_2_3 (x y z : ℝ) (h : x ≤ z) :
    x ≤ y ∧ y ≤ z ↔ |x-y|+|y-z| = |x-z| := by
  rw [show x-z = (x-y)+(y-z) by ring,eq_comm,exercise_2_2_2,p043_l50]; grind

theorem hint_2_2_3 (x y z : ℝ) (h : y < x) (k : x ≤ z) :
    |x-y|+|y-z| = |x-z| + 2*|x-y| ∧ 0 < |x-y| := by
  rw [abs_of_pos (sub_pos.mpr h),abs_of_nonpos (sub_nonpos.mpr (h.le.trans k)),
    abs_of_nonpos (sub_nonpos.mpr k)]
  constructor <;> linarith

theorem exercise_2_2_3_geometry (x y z : ℝ) (h : x ≤ z) :
    y ∈ Icc x z ↔ dist x y + dist y z = dist x z := by
  simpa [Real.dist_eq] using exercise_2_2_3 x y z h

theorem exercise_2_2_4 (x a ε : ℝ) : |x-a| < ε ↔ a-ε < x ∧ x < a+ε := by
  rw [abs_lt]; grind

theorem exercise_2_2_5 (a b x y : ℝ) (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) :
    |x-y| < b-a := by rw [abs_lt]; rw [mem_Ioo] at hx hy; grind

theorem exercise_2_2_5_geometry (a b x y : ℝ) (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) :
    dist x y < dist a b := by
  rw [Real.dist_eq,Real.dist_eq,abs_sub_comm a b,abs_of_pos (sub_pos.mpr (hx.1.trans hx.2))]
  exact exercise_2_2_5 a b x y hx hy

theorem exercise_2_2_6_a (x : ℝ) : |4*x-5| ≤ 13 ↔ -2 ≤ x ∧ x ≤ 9/2 := by
  rw [abs_le]; constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem exercise_2_2_6_b (x : ℝ) : |x^2-1| ≤ 3 ↔ -2 ≤ x ∧ x ≤ 2 := by
  have he : -2 ≤ x ∧ x ≤ 2 ↔ |x| ≤ 2 := abs_le.symm
  rw [abs_le,he,← sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),sq_abs]
  constructor
  · rintro ⟨_,h⟩; linarith
  · intro h; constructor <;> nlinarith

theorem exercise_2_2_7 (x : ℝ) : |x+1|+|x-2| = 7 ↔ x = 4 ∨ x = -3 := by
  simp only [abs_eq_max_neg,max_def]; split_ifs <;> grind

theorem exercise_2_2_8_a (x : ℝ) : |x+1| < |x-1| ↔ x < 0 := by
  rw [← sq_lt_sq₀ (abs_nonneg _) (abs_nonneg _),sq_abs,sq_abs]
  constructor <;> intro <;> nlinarith

theorem exercise_2_2_8_b (x : ℝ) : |x|+|x+1| < 2 ↔ -3/2 < x ∧ x < 1/2 := by
  simp only [abs_eq_max_neg,max_def]; split_ifs <;> grind

theorem exercise_2_2_9 (x : ℝ) :
    |x|-|x-1| = if x ≤ 0 then -1 else if x ≤ 1 then 2*x-1 else 1 := by
  simp only [abs_eq_max_neg,max_def]; split_ifs <;> linarith

theorem exercise_2_2_10 (x : ℝ) : 4 < |x+2|+|x-1| ∧ |x+2|+|x-1| < 5 ↔
    -3 < x ∧ x < -5/2 ∨ 3/2 < x ∧ x < 2 := by
  simp only [abs_eq_max_neg,max_def]; split_ifs <;> grind

theorem exercise_2_2_11 (x : ℝ) : |2*x-3| < 5 ∧ 2 < |x+1| ↔ 1 < x ∧ x < 4 := by
  rw [abs_lt,abs_eq_max_neg,lt_max_iff]; grind

theorem exercise_2_2_12_a (x y : ℝ) : |x| = |y| ↔ y = x ∨ y = -x := by rw [eq_comm,abs_eq_abs]

theorem exercise_2_2_12_b (x y : ℝ) : |x|+|y| = 1 ↔
    -1 ≤ x ∧ x ≤ 1 ∧ (y = 1-|x| ∨ y = |x|-1) := by
  simp only [abs_eq_max_neg,max_def]; split_ifs <;> grind

theorem exercise_2_2_12_c (x y : ℝ) :
    |x*y| = 2 ↔ x ≠ 0 ∧ (y = 2/x ∨ y = -2/x) := by
  by_cases hx : x = 0
  · subst x; norm_num
  rw [eq_div_iff hx,eq_div_iff hx,mul_comm y x]
  simp only [abs_eq_max_neg,max_def]; split_ifs <;> grind

theorem exercise_2_2_12_d (x y : ℝ) : |x|-|y| = 2 ↔ x = 2+|y| ∨ x = -(2+|y|) := by
  simp only [abs_eq_max_neg,max_def]; split_ifs <;> grind

theorem exercise_2_2_13_a (x y : ℝ) : |x| ≤ |y| ↔ -y ≤ x ∧ x ≤ y ∨ y ≤ x ∧ x ≤ -y := by
  rw [abs_eq_max_neg,abs_eq_max_neg]; simp only [max_le_iff,le_max_iff]; grind

theorem hint_2_2_13_a (x y : ℝ) (hy : 0 ≤ y) : |x| ≤ |y| ↔ -y ≤ x ∧ x ≤ y := by
  rw [abs_of_nonneg hy,abs_le]

theorem exercise_2_2_13_b (x y : ℝ) : |x|+|y| ≤ 1 ↔
    -1 ≤ x+y ∧ x+y ≤ 1 ∧ -1 ≤ x-y ∧ x-y ≤ 1 := by
  simp only [abs_eq_max_neg,max_def]; split_ifs <;> grind

theorem exercise_2_2_13_c (x y : ℝ) : |x*y| ≤ 2 ↔
    x = 0 ∨ x ≠ 0 ∧ -(2/|x|) ≤ y ∧ y ≤ 2/|x| := by
  by_cases h : x = 0
  · simp [h]
  rw [abs_mul,mul_comm,← le_div_iff₀ (abs_pos.mpr h),abs_le]
  simp [h]

theorem exercise_2_2_13_d (x y : ℝ) : 2 ≤ |x|-|y| ↔ x ≤ -(2+|y|) ∨ 2+|y| ≤ x := by
  rw [le_sub_iff_add_le,(show |x| = max x (-x) from abs_eq_max_neg),le_max_iff]; grind

theorem exercise_2_2_14 (a ε δ : ℝ) (he : 0 < ε) (hd : 0 < δ) :
    0 < min ε δ ∧ 0 < max ε δ ∧ ball a ε ∩ ball a δ = ball a (min ε δ) ∧
    ball a ε ∪ ball a δ = ball a (max ε δ) := by
  refine ⟨lt_min he hd,he.trans_le (le_max_left _ _),?_,?_⟩ <;>
    ext x <;> simp [mem_ball,lt_min_iff,lt_max_iff]

theorem exercise_2_2_15 (a b : ℝ) (h : a ≠ b) :
    ∃ ε > 0, ball a ε ∩ ball b ε = ∅ := by
  refine ⟨dist a b/2,half_pos (dist_pos.mpr h),eq_empty_iff_forall_notMem.mpr ?_⟩
  rintro x ⟨hx,hy⟩
  rw [mem_ball, dist_comm x a] at hx
  rw [mem_ball] at hy
  linarith [dist_triangle a x b]

theorem exercise_2_2_16_a (a b : ℝ) :
    max a b = (a+b+|a-b|)/2 ∧ min a b = (a+b-|a-b|)/2 := by
  simp only [abs_eq_max_neg,max_def,min_def]; split_ifs <;> constructor <;> linarith

theorem exercise_2_2_16_b (a b c : ℝ) : IsLeast {a,b,c} (min (min a b) c) := by
  constructor
  · simp only [mem_insert_iff,mem_singleton_iff,min_def]; split_ifs <;> simp
  · intro x hx
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    simp only [min_def]; split_ifs <;> grind

theorem exercise_2_2_17 (a b c : ℝ) :
    a+b+c-min (min a b) c-max (max a b) c = min (min (max a b) (max b c)) (max c a) := by
  simp only [min_def,max_def]; grind

theorem hint_2_2_17 (a b c : ℝ) (h : a ≤ b) (k : b ≤ c) :
    min (min (max a b) (max b c)) (max c a) = b := by
  rw [max_eq_right h,max_eq_right k,max_eq_left (h.trans k),min_eq_left k,min_eq_left k]

abbrev PositiveSquareRoot := @exercise_2_2_1_a
abbrev AbsoluteReciprocal := @hint_2_2_1_b
abbrev AbsoluteQuotient := @exercise_2_2_1_b
abbrev TriangleEquality := @exercise_2_2_2
abbrev WeakSameSign := @p043_l50
abbrev BetweenByDistance := @exercise_2_2_3
abbrev DetourExcess := @hint_2_2_3
abbrev SegmentGeometry := @exercise_2_2_3_geometry
abbrev AbsoluteInterval := @exercise_2_2_4
abbrev InteriorDistance := @exercise_2_2_5
abbrev InteriorGeometry := @exercise_2_2_5_geometry
abbrev ClosedAffineBand := @exercise_2_2_6_a
abbrev ClosedSquareBand := @exercise_2_2_6_b
abbrev DistanceSumSeven := @exercise_2_2_7
abbrev NearerNegativeUnit := @exercise_2_2_8_a
abbrev ShortDetour := @exercise_2_2_8_b
abbrev SaturatingRamp := @exercise_2_2_9
abbrev DistanceShell := @exercise_2_2_10
abbrev IntersectDistanceTests := @exercise_2_2_11
abbrev EqualMagnitudeLines := @exercise_2_2_12_a
abbrev DiamondEdges := @exercise_2_2_12_b
abbrev HyperbolaBranches := @exercise_2_2_12_c
abbrev OffsetRays := @exercise_2_2_12_d
abbrev VerticalCones := @exercise_2_2_13_a
abbrev UpperCone := @hint_2_2_13_a
abbrev FilledDiamond := @exercise_2_2_13_b
abbrev HyperbolicRegion := @exercise_2_2_13_c
abbrev HorizontalWedges := @exercise_2_2_13_d
abbrev ConcentricBalls := @exercise_2_2_14
abbrev SeparateCenters := @exercise_2_2_15
abbrev TwoExtrema := @exercise_2_2_16_a
abbrev ThreeMinimum := @exercise_2_2_16_b
abbrev MiddleByPairMaxima := @exercise_2_2_17
abbrev OrderedMiddle := @hint_2_2_17

end

end Bartle.RealAnalysis.Chapter02
