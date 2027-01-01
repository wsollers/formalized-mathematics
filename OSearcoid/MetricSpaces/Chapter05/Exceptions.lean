import OSearcoid.MetricSpaces.Chapter05.Balls
import Mathlib.Analysis.Normed.Module.Convex

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter05

open Set Metric Chapter01 Chapter02

abbrev Coordinates := Fin 2 → ℝ
def chargedBall (a : Coordinates) (r : ℝ) := {x | chargedDistance a x < r}
def halfCenter : Coordinates := fun _ => 1/2

theorem example_5_1_5_singleton {r : ℝ} (bounds : r ∈ Ioc (0 : ℝ) 1) :
    chargedBall 0 r = {0} := by
  ext x
  by_cases zero : x = 0
  · subst x
    simp [chargedBall, (example_1_1_15.1.zero 0 0).mpr rfl, bounds.1]
  have far : r ≤ chargedDistance 0 x := by
    rw [example_1_1_15.2, if_neg (Ne.symm zero), if_pos (Or.inl rfl)]
    linarith [bounds.2, (example_1_1_10 2).nonneg 0 x]
  simp [chargedBall, zero, not_lt.mpr far]
abbrev SurchargeIsolatesTheOrigin := @example_5_1_5_singleton

-- The Euclidean radius is one less because of Errata OSearcoid-009.
theorem example_5_1_5_corrected {r : ℝ} (large : 1 < r) :
    chargedBall 0 r = {x | x 0 ^ 2 + x 1 ^ 2 < (r-1)^2} := by
  ext x
  by_cases zero : x = 0
  · subst x
    have positive : 0 < (r-1)^2 := by exact sq_pos_of_pos (by linarith)
    simp [chargedBall, (example_1_1_15.1.zero 0 0).mpr rfl, positive, zero_lt_one.trans large]
  have formula : chargedDistance 0 x = 1 + √(x 0 ^ 2 + x 1 ^ 2) := by
    simp [example_1_1_15.2, Ne.symm zero, euclideanDistance, Fin.sum_univ_two]
  change chargedDistance 0 x < r ↔ x 0 ^ 2 + x 1 ^ 2 < (r-1)^2
  rw [formula, add_comm, ← lt_sub_iff_add_lt, Real.sqrt_lt' (by linarith : 0 < r-1)]
abbrev SurchargeReducesOrdinaryRadiusByOne := @example_5_1_5_corrected

theorem p089_l24_counterexample :
    chargedBall 0 2 ≠ {x : Coordinates | x 0 ^ 2 + x 1 ^ 2 < 4} := by
  rw [example_5_1_5_corrected (by norm_num : (1:ℝ) < 2)]
  intro equal
  have test := Set.ext_iff.mp equal (fun _ => 1)
  norm_num at test
abbrev RadiusTwoChargedDiscOmitsOneOne := p089_l24_counterexample

theorem p089_l32 {a : Coordinates} (offOrigin : a ≠ 0) {r : ℝ} (_positive : 0 < r) :
    chargedBall a r = {x | euclideanDistance a x < r ∧
      (x ≠ 0 ∨ 1 + euclideanDistance a 0 < r)} := by
  ext x
  by_cases zero : x = 0
  · subst x
    change chargedDistance a 0 < r ↔ euclideanDistance a 0 < r ∧
      ((0 : Coordinates) ≠ 0 ∨ 1 + euclideanDistance a 0 < r)
    rw [example_1_1_15.2, if_neg offOrigin, if_pos (Or.inr rfl), or_iff_right (not_not.mpr rfl)]
    exact ⟨fun near => ⟨by linarith, near⟩, And.right⟩
  simp [chargedBall, chargedDistance, originFee, offOrigin, zero]
abbrev AwayFromOriginOnlyTheOriginCanBeDeleted := @p089_l32

theorem example_5_1_5_punctured :
    chargedBall halfCenter 1 = {x | x ≠ 0 ∧ (x 0-1/2)^2 + (x 1-1/2)^2 < 1} := by
  have offOrigin : halfCenter ≠ 0 := fun equal => by
    have test := congrFun equal 0
    norm_num [halfCenter] at test
  rw [p089_l32 offOrigin zero_lt_one]
  have far : ¬ 1 + euclideanDistance halfCenter 0 < 1 := by
    linarith [(example_1_1_10 2).nonneg halfCenter 0]
  ext x
  simp only [mem_setOf_eq, far, or_false]
  rw [and_comm]
  simp [euclideanDistance, Fin.sum_univ_two, halfCenter, Real.sqrt_lt' zero_lt_one]
abbrev HalfCenterDiscHasAPuncture := example_5_1_5_punctured

theorem example_5_4_4_failure :
    ¬ Convex ℝ (chargedBall halfCenter 1) ∧
    (fun x => x + (halfCenter - 0)) '' chargedBall 0 1 ≠ chargedBall halfCenter 1 ∧
    ¬ ∃ f : Coordinates → Coordinates, f '' chargedBall 0 1 = chargedBall halfCenter 1 := by
  let direction : Coordinates := fun _ => 1/8
  have nonzero : direction ≠ 0 := fun equal => by
    have test := congrFun equal 0
    norm_num [direction] at test
  have left : direction ∈ chargedBall halfCenter 1 := by
    rw [example_5_1_5_punctured]
    exact ⟨nonzero, by norm_num [direction]⟩
  have right : -direction ∈ chargedBall halfCenter 1 := by
    rw [example_5_1_5_punctured]
    exact ⟨neg_ne_zero.mpr nonzero, by norm_num [direction]⟩
  have noImage : ¬ ∃ f : Coordinates → Coordinates,
      f '' chargedBall 0 1 = chargedBall halfCenter 1 := by
    rintro ⟨f, same⟩
    rw [example_5_1_5_singleton ⟨zero_lt_one, le_rfl⟩, image_singleton] at same
    rw [← same] at left right
    have test := congrFun ((mem_singleton_iff.mp left).trans (mem_singleton_iff.mp right).symm) 0
    norm_num [direction] at test
  refine ⟨fun convex => ?_, fun equal => noImage ⟨_, equal⟩, noImage⟩
  have middle := convex left right (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [smul_neg, add_neg_cancel, example_5_1_5_punctured] at middle
  exact middle.1 rfl
abbrev SurchargeBreaksConvexityAndSameRadiusShape := example_5_4_4_failure

abbrev SplitLine := Icc (0 : ℝ) 1 ∪ Icc 7 9
def eight : SplitLine := ⟨8, by norm_num [SplitLine]⟩
def upperPiece : Set SplitLine := {x | 7 ≤ x.val ∧ x.val ≤ 9}

private theorem splitDistance (x : SplitLine) : dist x eight = |x.val - 8| := rfl

theorem p090_l36 : closedBall eight 1 = upperPiece ∧ ball eight 7 = upperPiece := by
  constructor
  · ext x
    rw [mem_closedBall, splitDistance, abs_le]
    change _ ↔ 7 ≤ x.val ∧ x.val ≤ 9
    constructor <;> intro bounds <;> constructor <;> linarith [bounds.1, bounds.2]
  ext x
  rw [mem_ball, splitDistance, abs_lt]
  change _ ↔ 7 ≤ x.val ∧ x.val ≤ 9
  rcases x.property with lower | upper
  · have small : x.val ≤ 1 := lower.2
    constructor <;> intro bounds <;> exfalso <;> linarith [bounds.1]
  exact iff_of_true ⟨by linarith [upper.1], by linarith [upper.2]⟩ upper
abbrev SeparatedComponentIsBothOpenAndClosedBall := p090_l36

theorem question_5_1_8_closed :
    frontier (closedBall eight 1) = ∅ ∧
    sphere eight 1 = {x | x.val = 7 ∨ x.val = 9} := by
  constructor
  · rw [frontier, closure_closedBall, p090_l36.1, ← p090_l36.2, isOpen_ball.interior_eq,
      sdiff_self]
  ext x
  rw [mem_sphere, splitDistance, abs_eq_max_neg, max_def, mem_setOf_eq]
  split <;> grind
abbrev TwoSpherePointsAndNoClosedBallBoundary := question_5_1_8_closed

theorem question_5_1_8_open :
    frontier (ball eight 7) = ∅ ∧ sphere eight 7 = {x | x.val = 1} ∧
    frontier (ball eight 7) ≠ sphere eight 7 := by
  have empty : frontier (ball eight 7) = ∅ := by
    rw [p090_l36.2, ← p090_l36.1, question_5_1_8_closed.1]
  have level : sphere eight 7 = {x | x.val = 1} := by
    ext x
    rw [mem_sphere, splitDistance, abs_eq_max_neg, max_def, mem_setOf_eq]
    have bound : x.val ≤ 9 := by
      rcases x.property with lower | upper
      · linarith [lower.2]
      exact upper.2
    split <;> grind
  refine ⟨empty, level, ?_⟩
  rw [empty, level]
  exact Ne.symm (Set.Nonempty.ne_empty ⟨⟨1, by norm_num [SplitLine]⟩, rfl⟩)
abbrev SingleSpherePointAndNoOpenBallBoundary := question_5_1_8_open

theorem question_5_1_8_closure :
    closure (ball eight 7) = upperPiece ∧ closedBall eight 7 = upperPiece ∪ {x | x.val = 1} ∧
    closure (ball eight 7) ≠ closedBall eight 7 := by
  have closed : closure (ball eight 7) = upperPiece := by
    rw [p090_l36.2, ← p090_l36.1, closure_closedBall]
  have extra : closedBall eight 7 = upperPiece ∪ {x | x.val = 1} := by
    rw [← p090_l36.2, ← question_5_1_8_open.2.1]
    exact ball_union_sphere.symm
  refine ⟨closed, extra, ?_⟩
  rw [closed, extra]
  intro same
  have test := Set.ext_iff.mp same ⟨1, by norm_num [SplitLine]⟩
  norm_num [upperPiece] at test
abbrev SeparatedBallClosureMissesTheExtraEndpoint := question_5_1_8_closure

theorem p091_l15 : Diameter (ball eight 7) = ((2 : ℝ) : EReal) := by
  rw [p090_l36.2]
  apply le_antisymm
  · rw [← p090_l36.1]
    simpa using theorem_5_1_10_ii eight zero_lt_one
  let left : SplitLine := ⟨7, by norm_num [SplitLine]⟩
  let right : SplitLine := ⟨9, by norm_num [SplitLine]⟩
  have attained : dist left right = 2 := by
    change |(7 : ℝ)-9| = 2
    norm_num
  rw [← attained]
  exact dist_le_diameter (show left ∈ upperPiece by norm_num [left, upperPiece])
    (show right ∈ upperPiece by norm_num [right, upperPiece])
abbrev RadiusSevenBallHasDiameterTwo := p091_l15

theorem p091_l14 :
    letI := (example_1_1_7 Unit).toSpace
    Diameter (ball () 1) = 0 := by
  letI := (example_1_1_7 Unit).toSpace
  have singleton : ball () 1 = {()} := by ext x; cases x; simp
  rw [singleton, example_2_1_2_singleton]
abbrev PositiveRadiusCanHaveZeroDiameter := p091_l14

end OSearcoid.MetricSpaces.Chapter05
