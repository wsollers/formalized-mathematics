import OSearcoid.MetricSpaces.Chapter05.Exceptions
import OSearcoid.MetricSpaces.Chapter05.Neighborhoods
import OSearcoid.MetricSpaces.Chapter05.Gauge

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter05

open Set Metric Chapter01
open scoped Pointwise
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {r : ℝ}

theorem definition_5_4_1 (C : Set V) :
    Convex ℝ C ↔ ∀ a ∈ C, ∀ b ∈ C, ∀ t ∈ Icc (0 : ℝ) 1, (1-t) • a + t • b ∈ C := by
  constructor
  · exact fun convex _ left _ right _ weight =>
      convex left right (sub_nonneg.mpr weight.2) weight.1 (by ring)
  intro segments a left b right s t posS posT sum
  rw [show s = 1-t by linarith]
  exact segments a left b right t ⟨posT, by linarith⟩
abbrev ConvexityByClosedSegments := @definition_5_4_1

theorem p096_l14 {S : Set V} {u v : V} (left : u ∈ S) (right : v ∈ S)
    {t : ℝ} (weight : t ∈ Icc (0:ℝ) 1) (missing : (1-t) • u + t • v ∉ S) : ¬ Convex ℝ S :=
  fun convex => missing ((definition_5_4_1 S).mp convex u left v right t weight)
abbrev MissingPointOnAChordRefutesConvexity := @p096_l14

abbrev definition_5_4_2_open (V : Type*) [NormedAddCommGroup V] := ball (0 : V) 1
abbrev OpenUnitBall := @definition_5_4_2_open

abbrev definition_5_4_2_closed (V : Type*) [NormedAddCommGroup V] := closedBall (0 : V) 1
abbrev ClosedUnitBall := @definition_5_4_2_closed

theorem theorem_5_4_3_i (a : V) (_nonzero : a ≠ 0) (positive : 0 < r) :
    ball a r = a +ᵥ (r • definition_5_4_2_open V) := by
  rw [definition_5_4_2_open, smul_unitBall_of_pos positive, vadd_ball_zero]
abbrev OpenBallFromTranslatedDilatedUnitBall := @theorem_5_4_3_i

theorem theorem_5_4_3_ii (a : V) (_nonzero : a ≠ 0) (positive : 0 < r) :
    closedBall a r = a +ᵥ (r • definition_5_4_2_closed V) := by
  rw [definition_5_4_2_closed, smul_unitClosedBall_of_nonneg positive.le, vadd_closedBall_zero]
abbrev ClosedBallFromTranslatedDilatedUnitBall := @theorem_5_4_3_ii

theorem theorem_5_4_3_iii (a : V) (_nonzero : a ≠ 0) (_positive : 0 < r) :
    Convex ℝ (ball a r) ∧ Convex ℝ (closedBall a r) :=
  ⟨convex_ball _ _, convex_closedBall _ _⟩
abbrev BothKindsOfNormBallAreConvex := @theorem_5_4_3_iii

theorem example_5_4_4 (a b : V) (_positive : 0 < r) :
    (fun x => x + (b-a)) '' ball a r = ball b r := by
  ext y
  constructor
  · rintro ⟨x, inside, rfl⟩
    rwa [mem_ball, dist_eq_norm, show x + (b-a) - b = x-a by abel, ← dist_eq_norm]
  intro inside
  refine ⟨y - (b-a), ?_, sub_add_cancel _ _⟩
  rwa [mem_ball, dist_eq_norm, show y - (b-a) - a = y-b by abel, ← dist_eq_norm]
abbrev TranslationBetweenEqualRadiusOpenBalls := @example_5_4_4

theorem p095_l39 (a b : V) (_positive : 0 < r) :
    (fun x => x + (b-a)) '' closedBall a r = closedBall b r := by
  ext y
  constructor
  · rintro ⟨x, inside, rfl⟩
    rwa [mem_closedBall, dist_eq_norm, show x + (b-a) - b = x-a by abel, ← dist_eq_norm]
  intro inside
  refine ⟨y - (b-a), ?_, sub_add_cancel _ _⟩
  rwa [mem_closedBall, dist_eq_norm, show y - (b-a) - a = y-b by abel, ← dist_eq_norm]
abbrev TranslationBetweenEqualRadiusClosedBalls := @p095_l39

theorem p097_l04 : ¬ ∃ length : Coordinates → ℝ,
    IsNorm ℝ length ∧ (∀ x y, chargedDistance x y = length (x-y)) := by
  rintro ⟨length, _, formula⟩
  let one : Coordinates := fun _ => 1
  have oneNonzero : one ≠ 0 := fun equal => by
    have test := congrFun equal 0
    norm_num [one] at test
  have twiceNonzero : one + one ≠ 0 := fun equal => by
    have test := congrFun equal 0
    norm_num [one] at test
  have same : chargedDistance one 0 = chargedDistance (one+one) one := by
    rw [formula, formula, sub_zero, add_sub_cancel_right]
  have equalLengths : euclideanDistance (one+one) one = euclideanDistance one 0 := by
    simp [euclideanDistance]
  simp [chargedDistance, originFee, oneNonzero, twiceNonzero, equalLengths] at same
abbrev OriginSurchargeIsNotANormDistance := p097_l04

theorem example_5_4_5 (S : Set V) (a : S) (positive : 0 < r) :
    Subtype.val '' ball a r = S ∩ (a.val +ᵥ (r • definition_5_4_2_open V)) := by
  rw [theorem_5_3_1_i S a positive, definition_5_4_2_open, smul_unitBall_of_pos positive,
    vadd_ball_zero]
abbrev ArbitrarySubspaceBallIsATranslatedUnitBallTrace := @example_5_4_5

def outlier : Euclidean 2 := !₂[0,-1]
def raisedPlane : Set (Euclidean 2) := {x | 0 ≤ x 1} ∪ {outlier}
def lowerPoint : raisedPlane := ⟨outlier, Or.inr rfl⟩

private theorem raisedDistance (x : Euclidean 2) :
    dist x outlier ^ 2 = x 0 ^ 2 + (x 1 + 1)^2 := by
  rw [dist_comm, example_1_1_8.1, Real.sq_sqrt (by positivity)]
  simp [outlier]

theorem example_5_4_5_open : Subtype.val '' ball lowerPoint 1 = {outlier} := by
  rw [theorem_5_3_1_i _ _ zero_lt_one]
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨lowerPoint.property,
    mem_ball_self zero_lt_one⟩)
  rintro x ⟨above | same, near⟩
  · have small := (sq_lt_sq₀ dist_nonneg zero_le_one).mpr (mem_ball.mp near)
    change dist x outlier ^ 2 < 1 ^ 2 at small
    rw [raisedDistance] at small
    change 0 ≤ x 1 at above
    exfalso
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  exact same
abbrev OutlyingPointIsAloneInItsOpenUnitBall := example_5_4_5_open

theorem example_5_4_5_closed : Subtype.val '' closedBall lowerPoint 1 = {outlier, 0} := by
  rw [theorem_5_3_1_ii _ _ zero_lt_one]
  apply Subset.antisymm
  · rintro x ⟨above | same, near⟩
    · have small := (sq_le_sq₀ dist_nonneg zero_le_one).mpr (mem_closedBall.mp near)
      change dist x outlier ^ 2 ≤ 1 ^ 2 at small
      rw [raisedDistance] at small
      change 0 ≤ x 1 at above
      have horizontal : x 0 = 0 := by nlinarith [sq_nonneg (x 1)]
      have vertical : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      right
      apply mem_singleton_iff.mpr
      ext i; fin_cases i <;> simp [horizontal, vertical]
    exact Or.inl same
  rintro x (rfl | member)
  · exact ⟨lowerPoint.property, mem_closedBall_self zero_le_one⟩
  rw [mem_singleton_iff] at member
  subst x
  refine ⟨Or.inl (by change 0 ≤ (0 : Euclidean 2) 1; simp), ?_⟩
  change dist (0 : Euclidean 2) outlier ≤ 1
  rw [← sq_le_sq₀ dist_nonneg zero_le_one, raisedDistance]
  norm_num
abbrev ClosedUnitBallAddsJustTheFootOfThePerpendicular := example_5_4_5_closed

theorem p098_l37_counterexample :
    (2 : ℝ) ∈ ball (2 : ℝ) 1 ∧ -(2 : ℝ) ∉ ball (2 : ℝ) 1 := by
  norm_num [mem_ball, Real.dist_eq]
abbrev TranslatedBallNeedNotBeSymmetricAboutZero := p098_l37_counterexample

-- The reflection is about the centre of the ball because of Errata OSearcoid-013.
theorem p098_l38 (a x : V) (_positive : 0 < r) :
    (a + (a-x) ∈ ball a r ↔ x ∈ ball a r) ∧
    (a + (a-x) ∈ closedBall a r ↔ x ∈ closedBall a r) := by
  have same : dist (a + (a-x)) a = dist x a := by
    rw [dist_eq_norm, add_sub_cancel_left, ← dist_eq_norm, dist_comm]
  simp only [mem_ball, mem_closedBall, same, and_self]
abbrev NormBallsHaveSymmetryAboutTheirOwnCenters := @p098_l38

def exercise_5_16_definition (A : Set V) := (fun x => -x) '' A
abbrev ReflectedSet := @exercise_5_16_definition

theorem exercise_5_16_frontier (S : Set V) :
    frontier (exercise_5_16_definition S) = exercise_5_16_definition (frontier S) :=
  ((Homeomorph.neg V).image_frontier S).symm
abbrev NegationCommutesWithFrontier := @exercise_5_16_frontier

theorem exercise_5_16_interior (S : Set V) :
    interior (exercise_5_16_definition S) = exercise_5_16_definition (interior S) :=
  ((Homeomorph.neg V).image_interior S).symm
abbrev NegationCommutesWithInterior := @exercise_5_16_interior

theorem exercise_5_16_closure (S : Set V) :
    closure (exercise_5_16_definition S) = exercise_5_16_definition (closure S) :=
  ((Homeomorph.neg V).image_closure S).symm
abbrev NegationCommutesWithClosure := @exercise_5_16_closure

theorem p300_l03 {S : Set V} {z : V} (boundary : z ∈ frontier S) (positive : 0 < r) :
    ∃ x ∈ S, ∃ y ∈ Sᶜ, -x ∈ exercise_5_16_definition S ∧ -y ∉ exercise_5_16_definition S ∧
      ‖-z - -x‖ < r ∧ ‖-z - -y‖ < r := by
  obtain ⟨⟨x, inside, nearX⟩, ⟨y, outside, nearY⟩⟩ :=
    (theorem_5_2_1_ii z S).mp boundary r positive
  refine ⟨x, inside, y, outside, ⟨x, inside, rfl⟩, ?_, ?_, ?_⟩
  · rintro ⟨w, member, equal⟩
    exact outside ((neg_injective equal : w = y) ▸ member)
  · rw [show -z - -x = x-z by abel, ← dist_eq_norm]
    exact mem_ball.mp nearX
  rw [show -z - -y = y-z by abel, ← dist_eq_norm]
  exact mem_ball.mp nearY
abbrev ReflectionPreservesBothApproximatingWitnesses := @p300_l03

theorem exercise_5_17_interior {C : Set V} (convex : Convex ℝ C) : Convex ℝ (interior C) :=
  convex.interior
abbrev InteriorPreservesConvexity := @exercise_5_17_interior

theorem exercise_5_17_closure {C : Set V} (convex : Convex ℝ C) : Convex ℝ (closure C) :=
  convex.closure
abbrev ClosurePreservesConvexity := @exercise_5_17_closure

theorem exercise_5_17_frontier :
    Convex ℝ (Icc (0:ℝ) 1) ∧ ¬ Convex ℝ (frontier (Icc (0:ℝ) 1)) := by
  refine ⟨convex_Icc _ _, ?_⟩
  rw [frontier_Icc zero_le_one]
  apply p096_l14 (u := (0 : ℝ)) (v := 1) (t := 1/2) <;> norm_num
abbrev FrontierOfAConvexIntervalCanFailConvexity := exercise_5_17_frontier

end OSearcoid.MetricSpaces.Chapter05
