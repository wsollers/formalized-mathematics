import OSearcoid.MetricSpaces.Chapter02.Diameter
import OSearcoid.MetricSpaces.Chapter01.ProductDistances
import Mathlib.Analysis.Normed.Module.RCLike.Real

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter05

open Set Metric Chapter01 Chapter02
variable {X : Type*} [MetricSpace X] {r s : ℝ}

abbrev definition_5_1_1_open (x : X) (r : ℝ) (_positive : 0 < r) := ball x r
abbrev PositiveRadiusOpenBall := @definition_5_1_1_open

abbrev definition_5_1_1_closed (x : X) (r : ℝ) (_positive : 0 < r) := closedBall x r
abbrev PositiveRadiusClosedBall := @definition_5_1_1_closed

theorem example_5_1_2_open {a b : ℝ} (order : a < b) :
    0 < (b - a)/2 ∧ Ioo a b = ball ((a+b)/2) ((b-a)/2) :=
  ⟨by linarith, Real.Ioo_eq_ball a b⟩
abbrev RealOpenIntervalAsMidpointBall := @example_5_1_2_open

theorem example_5_1_2_closed {a b : ℝ} (order : a < b) :
    0 < (b - a)/2 ∧ Icc a b = closedBall ((a+b)/2) ((b-a)/2) :=
  ⟨by linarith, Real.Icc_eq_closedBall a b⟩
abbrev RealClosedIntervalAsMidpointBall := @example_5_1_2_closed

theorem p089_l07 (x : ℝ) (positive : 0 < r) :
    x-r < x+r ∧ ball x r = Ioo (x-r) (x+r) ∧ closedBall x r = Icc (x-r) (x+r) :=
  ⟨by linarith, Real.ball_eq_Ioo _ _, Real.closedBall_eq_Icc⟩
abbrev OnlyNondegenerateBoundedIntervalsOccurAsRealBalls := @p089_l07

theorem example_5_1_3 (center : ℂ) (positive : 0 < r) :
    ball center r = {z | (z.re-center.re)^2 + (z.im-center.im)^2 < r^2} := by
  ext z
  rw [mem_setOf_eq, mem_ball, dist_eq_norm, Complex.norm_eq_sqrt_sq_add_sq, Complex.sub_re, Complex.sub_im,
    Real.sqrt_lt' positive]
abbrev ComplexBallsAreDiscs := @example_5_1_3

theorem example_5_1_4 (a : Fin 2 → ℝ) (_positive : 0 < r) :
    {x | sumDistance a x < r} =
      {x | |(x 0 - a 0) + (x 1 - a 1)| < r ∧ |(x 0 - a 0) - (x 1 - a 1)| < r} := by
  ext x
  simp only [mem_setOf_eq, (example_1_1_13 2).2, abs_eq_max_neg, max_def]
  split_ifs <;> grind
abbrev TaxicabBallBetweenFourDiagonalLines := @example_5_1_4

theorem p089_l15 :
    {x : Fin 2 → ℝ | sumDistance (fun _ => 1) x < 3/4} =
    {x | |x 0 + x 1 - 2| < 3/4 ∧ |x 0 - x 1| < 3/4} := by
  rw [example_5_1_4 _ (by norm_num : (0:ℝ) < 3/4)]
  ext x
  simp only [mem_setOf_eq, show x 0 - 1 + (x 1 - 1) = x 0 + x 1 - 2 by ring,
    sub_sub_sub_cancel_right]
abbrev ThreeQuarterDiamondAtOneOne := p089_l15

theorem theorem_5_1_7_i (a : X) (_positive : 0 < r) :
    frontier (ball a r) ⊆ sphere a r := frontier_ball_subset_sphere
abbrev OpenBallBoundaryLiesOnSphere := @theorem_5_1_7_i

theorem theorem_5_1_7_ii (a : X) (_positive : 0 < r) :
    frontier (closedBall a r) ⊆ sphere a r := frontier_closedBall_subset_sphere
abbrev ClosedBallBoundaryLiesOnSphere := @theorem_5_1_7_ii

theorem theorem_5_1_7_iii (a : X) (_positive : 0 < r) : IsOpen (ball a r) := isOpen_ball
abbrev OpenBallIsOpen := @theorem_5_1_7_iii

theorem theorem_5_1_7_iv (a : X) (_positive : 0 < r) : IsClosed (closedBall a r) :=
  isClosed_closedBall
abbrev ClosedBallIsClosed := @theorem_5_1_7_iv

theorem theorem_5_1_9_i (a : X) (_positive : 0 < r) :
    closure (ball a r) ⊆ closedBall a r := closure_ball_subset_closedBall
abbrev OpenBallClosureContainedInClosedBall := @theorem_5_1_9_i

theorem theorem_5_1_9_ii (a : X) (_positive : 0 < r) :
    ball a r ⊆ interior (closedBall a r) := ball_subset_interior_closedBall
abbrev ClosedBallInteriorContainsOpenBall := @theorem_5_1_9_ii

theorem theorem_5_1_10_ii (a : X) (_positive : 0 < r) :
    Diameter (closedBall a r) ≤ ((2*r : ℝ) : EReal) := by
  refine iSup₂_le fun x insideX => iSup₂_le fun y insideY => EReal.coe_le_coe_iff.mpr ?_
  linarith [dist_triangle_right x y a, mem_closedBall.mp insideX, mem_closedBall.mp insideY]
abbrev ClosedBallDiameterBound := @theorem_5_1_10_ii

theorem theorem_5_1_10_i (a : X) (positive : 0 < r) :
    Diameter (ball a r) ≤ ((2*r : ℝ) : EReal) := by
  refine iSup₂_le fun x insideX => iSup₂_le fun y insideY => ?_
  exact (dist_le_diameter (ball_subset_closedBall insideX)
    (ball_subset_closedBall insideY)).trans (theorem_5_1_10_ii a positive)
abbrev OpenBallDiameterBound := @theorem_5_1_10_i

theorem theorem_5_1_10_iii {a z : X} (_radius : 0 < r) (_other : 0 < s)
    (inside : z ∈ ball a r) : ball a s ⊆ ball z (r+s) := by
  intro x member
  exact mem_ball.mpr (by linarith [dist_triangle_right x z a, mem_ball.mp inside,
    mem_ball.mp member])
abbrev OpenBallRecenteringInclusion := @theorem_5_1_10_iii

theorem theorem_5_1_10_iv {a z : X} (_radius : 0 < r) (_other : 0 < s)
    (inside : z ∈ closedBall a r) : closedBall a s ⊆ closedBall z (r+s) := by
  intro x member
  exact mem_closedBall.mpr (by linarith [dist_triangle_right x z a, mem_closedBall.mp inside,
    mem_closedBall.mp member])
abbrev ClosedBallRecenteringInclusion := @theorem_5_1_10_iv

theorem question_5_1_11 (x : X) :
    (∀ r ∈ Ioc (0 : ℝ) 1, {y | discrete x y < r} = {x}) ∧
    ∀ r : ℝ, 1 < r → {y | discrete x y < r} = univ := by
  classical
  constructor
  · intro t bounds
    ext y
    by_cases equal : x = y
    · subst y; simp [discrete, bounds.1]
    simp [discrete, equal, Ne.symm equal, not_lt.mpr bounds.2]
  intro t large
  exact eq_univ_of_forall fun y => by
    change discrete x y < t
    unfold discrete
    split <;> linarith
abbrev DiscreteBallChangesOnlyAboveOne := @question_5_1_11

theorem p092_l06 {a b : Euclidean 2} (positive : 0 < r) (other : 0 < s)
    (same : ball a r = ball b s) : a = b ∧ r = s := by
  have sizes := congrArg Metric.diam same
  rw [Metric.diam_ball_eq a positive.le, Metric.diam_ball_eq b other.le] at sizes
  have radii : r = s := by linarith
  subst s
  refine ⟨?_, rfl⟩
  by_contra different
  have length : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr different)
  let factor := r / ‖a - b‖
  have posFactor : 0 < factor := div_pos positive length
  have product : factor * ‖a - b‖ = r := div_mul_cancel₀ r length.ne'
  have closed := congrArg closure same
  rw [closure_ball a positive.ne', closure_ball b positive.ne'] at closed
  have near : a + factor • (a - b) ∈ closedBall a r := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos posFactor, product]
  rw [closed, mem_closedBall, dist_eq_norm,
    show a + factor • (a - b) - b = (1 + factor) • (a - b) by
      rw [add_smul, one_smul]; abel, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by linarith : 0 < 1 + factor)] at near
  nlinarith
abbrev EuclideanPlaneBallDeterminesCenterAndRadius := @p092_l06

theorem p092_l07 (a b : Euclidean 2) (different : a ≠ b) :
    let pair : Set (Euclidean 2) := {a,b}
    let left : pair := ⟨a, by simp [pair]⟩
    let right : pair := ⟨b, by simp [pair]⟩
    left ≠ right ∧ ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ r ≠ s ∧ ball left r = ball right s := by
  intro pair left right
  have positive : 0 < dist a b := dist_pos.mpr different
  refine ⟨fun equal => different (congrArg Subtype.val equal), dist a b + 1, dist a b + 2,
    by linarith, by linarith, by linarith, ?_⟩
  ext x
  change dist x.val a < dist a b + 1 ↔ dist x.val b < dist a b + 2
  rcases (show x.val = a ∨ x.val = b from x.property) with leftPoint | rightPoint
  · rw [leftPoint, dist_self]; constructor <;> intro <;> linarith
  rw [rightPoint, dist_self, dist_comm b a]; constructor <;> intro <;> linarith
abbrev TwoPointPlaneSubspaceLosesBothParameters := p092_l07

def ballFamily (d : X → X → ℝ) : Set (Set X) :=
  {B | ∃ a r, 0 < r ∧ B = {x | d a x < r}}

theorem question_5_1_12_unlabelled {d : X → X → ℝ} (metric : IsMetric d)
    {c : ℝ} (positive : 0 < c) :
    IsMetric (fun x y => c * d x y) ∧ ballFamily (fun x y => c * d x y) = ballFamily d ∧
    (∀ x y, x ≠ y → c ≠ 1 → c * d x y ≠ d x y) := by
  refine ⟨scaleMetric metric positive, Subset.antisymm ?_ ?_, ?_⟩
  · rintro _ ⟨a, t, pos, rfl⟩
    refine ⟨a, t/c, div_pos pos positive, ?_⟩
    ext x
    simp only [mem_setOf_eq, lt_div_iff₀ positive, mul_comm c]
  · rintro _ ⟨a, t, pos, rfl⟩
    exact ⟨a, c*t, mul_pos positive pos, Set.ext fun _ => (mul_lt_mul_iff_right₀ positive).symm⟩
  intro x y apart changed equality
  exact changed (mul_right_cancel₀ (mt (metric.zero x y).mp apart)
    (equality.trans (one_mul _).symm))
abbrev PositiveScalingPreservesUnlabelledBalls := @question_5_1_12_unlabelled

theorem question_5_1_12 (a b : X) :
    IsGLB {t : ℝ | 0 < t ∧ b ∈ ball a t} (dist a b) := by
  have formula : {t : ℝ | 0 < t ∧ b ∈ ball a t} = Ioi (dist a b) := by
    ext t
    rw [mem_setOf_eq, mem_ball, dist_comm b a, mem_Ioi]
    exact ⟨And.right, fun closer => ⟨dist_nonneg.trans_lt closer, closer⟩⟩
  rw [formula]
  refine ⟨fun _ greater => le_of_lt greater, fun bound lower => le_of_not_gt ?_⟩
  intro greater
  obtain ⟨t, above, below⟩ := exists_between greater
  exact below.not_ge (lower (show t ∈ Ioi (dist a b) from above))
abbrev LabelledBallsRecoverDistanceByInfimum := @question_5_1_12

end OSearcoid.MetricSpaces.Chapter05
