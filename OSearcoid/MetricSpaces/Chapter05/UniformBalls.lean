import OSearcoid.MetricSpaces.Chapter01.Examples
import Mathlib.Analysis.Convex.Basic

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter05

open Set Chapter01

abbrev IntervalMap := Chapter01.Segment → Chapter01.Segment
def graphGap := uniformGap (fun f : IntervalMap => fun x => (f x).val)

private theorem pointBound (f g : IntervalMap) (x : Chapter01.Segment) :
    |(f x).val - (g x).val| ≤ graphGap f g := by
  refine le_ciSup (f := fun y => |(f y).val - (g y).val|) ?_ x
  refine ⟨1, ?_⟩
  rintro _ ⟨y, rfl⟩
  rw [abs_le]
  constructor <;> linarith [(f y).property.1, (f y).property.2, (g y).property.1, (g y).property.2]

theorem p089_l45 {f g : IntervalMap} {r : ℝ} (near : graphGap f g < r) :
    ∀ x, |(f x).val - (g x).val| < r :=
  fun x => (pointBound f g x).trans_lt near
abbrev UniformClosenessImpliesPointwiseCloseness := @p089_l45

-- One bound below the radius serves all points because of Errata OSearcoid-010.
theorem example_5_1_6_corrected (f g : IntervalMap) {r : ℝ} (_positive : 0 < r) :
    graphGap f g < r ↔ ∃ bound < r, ∀ x, |(f x).val - (g x).val| ≤ bound := by
  letI : Nonempty Chapter01.Segment := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  exact ⟨fun near => ⟨_, near, pointBound f g⟩, fun ⟨_, strict, uniform⟩ =>
    (ciSup_le uniform).trans_lt strict⟩
abbrev StrictUniformBallNeedsCommonSlack := @example_5_1_6_corrected

private def offset (x : Chapter01.Segment) : ℝ := if x.val = 1 then 0 else x.val / 8

private theorem offsetBounds (x : Chapter01.Segment) : offset x ∈ Ico (0 : ℝ) (1/8) := by
  unfold offset
  split
  · norm_num
  next different =>
    exact ⟨by linarith [x.property.1], by linarith [lt_of_le_of_ne x.property.2 different]⟩

private def displaced (f : IntervalMap) : IntervalMap := fun x =>
  ⟨if (f x).val ≤ 1/2 then (f x).val + offset x else (f x).val - offset x, by
    obtain ⟨nonnegative, small⟩ := offsetBounds x
    split <;> constructor <;> linarith [(f x).property.1, (f x).property.2]⟩

theorem p089_l47_counterexample (f : IntervalMap) :
    ∃ g : IntervalMap, (∀ x, |(f x).val - (g x).val| < 1/8) ∧ graphGap f g = 1/8 := by
  letI : Nonempty Chapter01.Segment := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  have error (x : Chapter01.Segment) : |(f x).val - (displaced f x).val| = offset x := by
    simp only [displaced, abs_eq_max_neg, max_def]
    split_ifs <;> linarith [(offsetBounds x).1]
  refine ⟨displaced f, fun x => (error x).trans_lt (offsetBounds x).2, le_antisymm ?_ ?_⟩
  · exact ciSup_le fun x => (error x).le.trans (offsetBounds x).2.le
  by_contra! small
  have lower : 0 ≤ graphGap f (displaced f) := example_1_1_17.nonneg _ _
  let x : Chapter01.Segment := ⟨(1 + 8 * graphGap f (displaced f))/2,
    by constructor <;> linarith⟩
  have below : x.val ≠ 1 := by dsimp [x]; linarith
  have test := pointBound f (displaced f) x
  rw [error, offset, if_neg below] at test
  dsimp [x] at test
  linarith
abbrev PointwiseEighthTubeCanReachSupremumAtEveryCenter := p089_l47_counterexample

theorem p089_l54 (height : Chapter01.Segment) :
    min 1 (height.val + 1/8) - max 0 (height.val - 1/8) =
      1/4 - max 0 (1/8 - height.val) - max 0 (height.val + 1/8 - 1) := by
  simp only [min_def, max_def]
  split_ifs <;> linarith
abbrev GraphTubeHeightAfterClippingAtUnitInterval := p089_l54

def graphTube (f : IntervalMap) : Set (ℝ × ℝ) :=
  {p | ∃ x : Chapter01.Segment, p.1 = x.val ∧ p.2 ∈ Chapter01.Segment ∧
    |(f x).val - p.2| < 1/8}

theorem p097_l20_chord (f : IntervalMap) (x y : Chapter01.Segment)
    (bend : ∀ z : Chapter01.Segment, z.val = (x.val+y.val)/2 →
      1/8 ≤ |(f z).val - ((f x).val+(f y).val)/2|) :
    ¬ Convex ℝ (graphTube f) := by
  have graph (t : Chapter01.Segment) : (t.val, (f t).val) ∈ graphTube f :=
    ⟨t, rfl, (f t).property, by norm_num⟩
  intro convex
  obtain ⟨z, midpoint, _, close⟩ := convex (graph x) (graph y)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  change 1/2*x.val + 1/2*y.val = z.val at midpoint
  change |(f z).val - (1/2*(f x).val + 1/2*(f y).val)| < 1/8 at close
  rw [show 1/2*(f x).val + 1/2*(f y).val = ((f x).val + (f y).val)/2 by ring] at close
  exact close.not_ge (bend z (by linarith))
abbrev AChordWithEnoughVerticalDeviationLeavesTheTube := p097_l20_chord

def interpolate (g h : IntervalMap) (t : ℝ) (weight : t ∈ Icc (0 : ℝ) 1) : IntervalMap :=
  fun x => ⟨t * (g x).val + (1-t) * (h x).val,
    convex_Icc (𝕜 := ℝ) (0 : ℝ) 1 (g x).property (h x).property weight.1
      (sub_nonneg.mpr weight.2) (by ring)⟩

-- The hypotheses are strict uniform bounds because of Errata OSearcoid-010.
theorem example_5_4_6 {f g h : IntervalMap} {r : ℝ} (_positive : 0 < r)
    (first : graphGap f g < r) (second : graphGap f h < r)
    {t : ℝ} (weight : t ∈ Icc (0 : ℝ) 1) : graphGap f (interpolate g h t weight) < r := by
  letI : Nonempty Chapter01.Segment := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  refine lt_of_le_of_lt (b := max (graphGap f g) (graphGap f h)) ?_ (max_lt first second)
  apply ciSup_le
  intro x
  have left := abs_le.mp ((pointBound f g x).trans (le_max_left _ (graphGap f h)))
  have right := abs_le.mp ((pointBound f h x).trans (le_max_right (graphGap f g) _))
  have combination := convex_Icc (𝕜 := ℝ) _ _
    (show (f x).val - (g x).val ∈ Icc _ _ from left)
    (show (f x).val - (h x).val ∈ Icc _ _ from right)
    weight.1 (sub_nonneg.mpr weight.2) (show t + (1-t) = 1 by ring)
  apply abs_le.mpr
  simp only [interpolate]
  rw [show (f x).val - (t * (g x).val + (1-t) * (h x).val) =
    t • ((f x).val - (g x).val) + (1-t) • ((f x).val - (h x).val) by
      simp only [smul_eq_mul]; ring]
  exact combination
abbrev UniformBallsOfIntervalMapsAreConvex := @example_5_4_6

theorem p097_l22 (f : IntervalMap) :
    ∃ g h : IntervalMap,
      (∀ x, |(f x).val - (g x).val| < 1/8 ∧ |(f x).val - (h x).val| < 1/8) ∧
      ∀ t (weight : t ∈ Icc (0 : ℝ) 1), graphGap f (interpolate g h t weight) = 1/8 := by
  obtain ⟨g, inside, equality⟩ := p089_l47_counterexample f
  refine ⟨g, g, fun x => ⟨inside x, inside x⟩, fun t weight => ?_⟩
  have constant : interpolate g g t weight = g := by
    funext x
    apply Subtype.ext
    simp only [interpolate]
    ring
  rwa [constant]
abbrev GraphInclusionAloneDoesNotGiveStrictConvexCombinationBound := p097_l22

end OSearcoid.MetricSpaces.Chapter05
