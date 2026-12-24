import OSearcoid.MetricSpaces.Chapter13.Pullback
import OSearcoid.MetricSpaces.Chapter05.BallFamilies
import OSearcoid.MetricSpaces.Chapter09.Slopes
import OSearcoid.MetricSpaces.Chapter07.Ramps

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter13

open Chapter04 hiding Ray
open Set Function Metric Filter Bornology Chapter01 Chapter02 Chapter05 Chapter06
  Chapter07 Chapter08 Chapter09
open scoped Topology
variable {X : Type*}

theorem example_13_1_6_scale [space : MetricSpace X] {c : ℝ} (positive : 0 < c) :
    TopologicallyEquivalent (scaleMetric (metricDist X) positive).toSpace space :=
  scalePreservesTopology positive
abbrev PositiveScalarMultiplesHaveTheOriginalTopology := @example_13_1_6_scale

theorem example_13_1_6_compress [space : MetricSpace X] :
    TopologicallyEquivalent (exercise_1_11 (metricDist X)).toSpace space := exercise_4_11 space
abbrev CompressionHasTheOriginalTopology := @example_13_1_6_compress

theorem example_13_1_6_inverse :
    TopologicallyEquivalent inversion (inferInstance : MetricSpace Ray) := example_5_3_2_topology
abbrev InversionHasTheOriginalPositiveRayTopology := example_13_1_6_inverse

theorem example_13_1_7 [space : MetricSpace X] [DiscreteTopology X] :
    TopologicallyEquivalent space (example_1_1_7 X).toSpace := by
  ext S
  refine iff_of_true (discreteTopology_iff_forall_isOpen.mp ‹DiscreteTopology X› S) ?_
  apply (metricOpensCriterion _ _).mpr
  refine fun x member => ⟨1, zero_lt_one, fun y near => ?_⟩
  by_cases equal : y = x
  · exact equal.symm ▸ member
  change Chapter01.discrete y x < 1 at near
  simp [Chapter01.discrete, equal] at near
abbrev DiscreteTopologiesAgreeWithTheUnitDistanceTopology := @example_13_1_7

theorem question_13_1_10_reciprocals :
    CauchySeq inversesOnRay ∧ ¬ cauchyFor inversion inversesOnRay :=
  ⟨question_6_8_7_usual.2, question_6_8_7.2.2⟩
abbrev InversionDestroysTheCauchyPropertyOfReciprocals := question_13_1_10_reciprocals

theorem question_13_1_10_counts :
    cauchyFor inversion countsOnRay ∧ ¬ CauchySeq countsOnRay :=
  ⟨question_6_8_7.2.1, question_6_8_7_usual.1⟩
abbrev InversionMakesTheCountingSequenceCauchy := question_13_1_10_counts

def halfRay : Set Ray := {x | 1/2 < x.val}
def rayOne : Ray := ⟨1, mem_Ioi.mpr zero_lt_one⟩

theorem example_13_1_12_ball :
    halfRay = reciprocalBall rayOne 1 ∧ ¬ IsBounded halfRay ∧ boundedFor inversion halfRay := by
  have formula : halfRay = reciprocalBall rayOne 1 := by
    rw [example_5_3_2_unbounded rayOne zero_lt_one (by simp [rayOne])]
    norm_num [rayOne, halfRay]
  refine ⟨formula, ?_, ?_⟩
  · rw [formula, theorem_7_1_1_i, (example_5_3_2_diameter rayOne zero_lt_one
      (by simp [rayOne])).1]
    exact lt_irrefl _
  rw [formula]
  letI := inversion.toPseudoMetricSpace
  exact isBounded_ball (x := rayOne) (r := 1)
abbrev AnUnboundedHalfRayIsAnInverseUnitBall := example_13_1_12_ball

theorem example_13_1_12_diameter : (letI := inversion; Diameter halfRay) = 2 := by
  let point (s : ℝ) (positive : 0 < s) : Ray := ⟨s⁻¹, inv_pos.mpr positive⟩
  have member (s : ℝ) (positive : 0 < s) (small : s < 2) : point s positive ∈ halfRay := by
    change (1:ℝ)/2 < s⁻¹
    rw [← one_div, div_lt_div_iff₀ (by norm_num) positive]
    linarith
  have castTwo : ((2 : ℝ) : EReal) = 2 := by
    simpa only [Nat.cast_ofNat] using (EReal.coe_natCast (n := 2))
  have limit : Tendsto (fun n => ((2 - 2 * reciprocal n : ℝ) : EReal)) atTop (𝓝 2) := by
    rw [← castTwo]
    apply EReal.tendsto_coe.mpr
    simpa only [mul_zero, sub_zero] using
      (tendsto_const_nhds (x := (2:ℝ))).sub (example_6_1_7.const_mul 2)
  letI := inversion
  refine le_antisymm ?_ (le_of_tendsto limit (Eventually.of_forall fun n => ?_))
  · rw [example_13_1_12_ball.1]
    have bound := theorem_5_1_10_i rayOne (show (0:ℝ) < 1 by norm_num)
    rw [mul_one, castTwo] at bound
    exact bound
  obtain ⟨positive, small⟩ := reciprocalBounds n
  have estimate := dist_le_diameter (member _ (show 0 < 2 - reciprocal n by linarith)
    (by linarith)) (member _ positive (by linarith))
  change ((|((2 - reciprocal n)⁻¹)⁻¹ - (reciprocal n)⁻¹⁻¹| : ℝ) : EReal) ≤ _ at estimate
  rw [inv_inv, inv_inv, abs_of_nonneg (by linarith), show 2 - reciprocal n - reciprocal n =
    2 - 2 * reciprocal n by ring] at estimate
  exact estimate
abbrev InverseUnitBallOnThePositiveRayHasDiameterTwo := example_13_1_12_diameter

theorem p248_l31 : TotallyBounded shortRay ∧ ¬ boundedFor inversion shortRay :=
  ⟨p134_l06.1, p300_l67.2⟩
abbrev TopologicalEquivalenceMaySendTotallyBoundedSetsToUnboundedOnes := p248_l31

theorem p250_l04 : TopologicallyEquivalent inversion (inferInstance : MetricSpace Ray) ∧
    ballFamily inversion.dist ≠ ballFamily (dist : Ray → Ray → ℝ) := by
  refine ⟨example_13_1_6_inverse, fun same => ?_⟩
  have present : reciprocalBall rayOne 1 ∈ ballFamily inversion.dist := by
    refine ⟨rayOne, 1, zero_lt_one, ?_⟩
    ext x
    change |x.val⁻¹ - rayOne.val⁻¹| < 1 ↔ |rayOne.val⁻¹ - x.val⁻¹| < 1
    rw [abs_sub_comm]
  rw [same] at present
  obtain ⟨center, radius, positive, ballEq⟩ := present
  apply (example_5_3_2_diameter rayOne zero_lt_one (by simp [rayOne])).2 center radius positive
  rw [ballEq]
  ext x
  simp only [mem_setOf_eq, mem_ball, dist_comm center x]
abbrev CompatibleRayMetricsNeedNotGiveTheSameFamilyOfBalls := p250_l04

theorem p250_l05 {d e : MetricSpace X} (same : ballFamily d.dist = ballFamily e.dist) :
    TopologicallyEquivalent d e := by
  have unions (space : MetricSpace X) {S : Set X} (present : S.Nonempty) :
      S ∈ MetricTopology space ↔
        ∃ family ⊆ ballFamily space.dist, family.Nonempty ∧ S = ⋃₀ family := by
    letI := space
    exact theorem_5_2_2_iii present
  ext S
  rcases S.eq_empty_or_nonempty with rfl | present
  · exact iff_of_true (@isOpen_empty X (underlyingTopology d)) (@isOpen_empty X (underlyingTopology e))
  rw [unions d present, unions e present, same]
abbrev IdenticalBallFamiliesForceIdenticalTopologies := @p250_l05

theorem p250_l09 : ¬ UniformContinuous bend := by
  intro uniform
  obtain ⟨δ, positive, controls⟩ := Metric.uniformContinuous_iff.mp uniform 1 zero_lt_one
  let x := 1/δ
  have pos : 0 < x := by unfold x; positivity
  have near : dist (x + δ/2) x < δ := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos positive)]
    exact half_lt_self positive
  have small := controls near
  rw [Real.dist_eq, bend, bend, if_neg (not_lt.mpr (by linarith)),
    if_neg (not_lt.mpr pos.le), abs_lt] at small
  have unit : x * δ = 1 := by unfold x; field_simp
  nlinarith [sq_nonneg δ]
abbrev HalfQuadraticStretchIsNotUniformlyContinuous := p250_l09

theorem question_13_2_5 :
    ballFamily exercise_1_15.toSpace.dist = ballFamily (dist : ℝ → ℝ → ℝ) ∧
    TopologicallyEquivalent exercise_1_15.toSpace (inferInstance : MetricSpace ℝ) ∧
    ¬ UniformlyEquivalent (inferInstance : MetricSpace ℝ) exercise_1_15.toSpace := by
  refine ⟨exercise_5_12, p250_l05 exercise_5_12, fun same => p250_l09 ?_⟩
  apply Metric.uniformContinuous_iff.mpr
  intro ε positive
  obtain ⟨δ, above, controls⟩ := (uniformRadii _ _ id).mp same.1 ε positive
  exact ⟨δ, above, fun x y near => (p099_l48 x y).symm.trans_lt (controls near)⟩
abbrev EqualOpenBallsDoNotDetermineTheUniformity := question_13_2_5

abbrev unitCounting := (example_1_1_7 ℕ).toSpace

theorem p250_l13 : LipschitzStronger (inferInstance : MetricSpace ℕ) unitCounting ∧
    UniformlyStronger unitCounting (inferInstance : MetricSpace ℕ) := by
  refine ⟨unitComparison ?_, example_9_1_10 ℕ id⟩
  intro x y
  change Chapter01.discrete x y ≤ dist x y
  by_cases equal : x = y
  · simp [Chapter01.discrete, equal]
  rw [Chapter01.discrete, if_neg equal]
  exact Nat.pairwise_one_le_dist equal
abbrev CountingDistanceDominatesUnitDistanceWithUniformInverse := p250_l13

theorem question_13_2_6_bounded :
    UniformlyEquivalent (inferInstance : MetricSpace ℕ) unitCounting ∧
    boundedFor unitCounting univ ∧ ¬ IsBounded (univ : Set ℕ) := by
  refine ⟨⟨theorem_13_3_2_i p250_l13.1, p250_l13.2⟩, (example_7_8_6 _ infinite_univ).1, ?_⟩
  intro bounded
  obtain ⟨N, upper⟩ := bounded.bddAbove
  exact Nat.not_succ_le_self N (upper (mem_univ (N+1)))
abbrev UniformEquivalenceCanChangeBoundednessOnTheCountingNumbers := question_13_2_6_bounded

theorem p250_l17 : (letI := unitCounting; closedBall 0 1 = (univ : Set ℕ)) ∧
    ¬ totalFor unitCounting univ := by
  refine ⟨eq_univ_of_forall fun n => ?_, (example_7_8_6 _ infinite_univ).2⟩
  change Chapter01.discrete n 0 ≤ 1
  unfold Chapter01.discrete
  split <;> norm_num
abbrev TheDiscreteClosedUnitBallIsNotTotallyBounded := p250_l17

theorem question_13_2_6_nearest : definition_7_11_2 ℕ ∧ ¬ nearestFor unitCounting :=
  ⟨theorem_7_11_1_i.mpr inferInstance, (example_7_11_4_discrete ℕ).2.2⟩
abbrev UniformEquivalenceCanChangeTheNearestPointProperty := question_13_2_6_nearest

theorem p252_l17 {k x : ℝ} (positive : 0 < k) (lower : (k^2-1)/(k^2+1) < x)
    (upper : x < 1) : 1+x > k^2*(1-x) ∧ √(1-x^2) > k*(1-x) := by
  have first : 1+x > k^2*(1-x) := by
    have := (div_lt_iff₀ (by positivity : 0 < k^2+1)).mp lower
    nlinarith
  refine ⟨first, ?_⟩
  have sq : (k*(1-x))^2 < 1-x^2 := by
    nlinarith [mul_lt_mul_of_pos_right first (sub_pos.mpr upper)]
  exact Real.lt_sqrt_of_sq_lt sq
abbrev TheQuarterCircleExceedsEveryEndpointSlope := @p252_l17

def quarter (x : Segment) : Segment :=
  ⟨semicircle x, Real.sqrt_nonneg _, (Real.sqrt_le_iff.mpr
    ⟨zero_le_one, by nlinarith [sq_nonneg x.val]⟩)⟩

theorem p252_l25 : Involutive quarter := by
  intro x
  apply Subtype.ext
  change √(1 - (√(1-x.val^2))^2) = x.val
  rw [Real.sq_sqrt (by nlinarith [x.property.1, x.property.2]), sub_sub_cancel,
    Real.sqrt_sq x.property.1]
abbrev TheQuarterCircleMapIsItsOwnInverse := p252_l25

theorem p252_l15 : UniformContinuous quarter ∧ ¬ hasConstant quarter := by
  refine ⟨(uniformContinuousOn_iff_restrict.mp example_9_5_2.2.2).subtype_mk
    (fun x => (quarter x).property), ?_⟩
  rintro ⟨k, positive, controls⟩
  exact example_9_5_2.2.1 ⟨k, positive, fun x hx y hy =>
    controls ⟨x, hx.1, hx.2.le⟩ ⟨y, hy.1, hy.2.le⟩⟩
abbrev TheQuarterCircleIsUniformButNotLipschitz := p252_l15

abbrev quarterMetric := pullbackDistance p252_l25.injective

theorem example_13_3_4_uniform :
    UniformlyEquivalent (inferInstance : MetricSpace Segment) quarterMetric := by
  refine ⟨(exercise_13_4_forward p252_l25.injective).mpr p252_l15.1,
    (uniformRadii _ _ id).mpr ?_⟩
  intro ε positive
  obtain ⟨δ, above, controls⟩ := Metric.uniformContinuous_iff.mp p252_l15.1 ε positive
  exact ⟨δ, above, fun x y near => by
    change dist x y < ε
    simpa only [p252_l25 x, p252_l25 y] using @controls (quarter x) (quarter y) near⟩
abbrev QuarterCirclePullbackIsUniformlyEquivalent := example_13_3_4_uniform

theorem example_13_3_4_incomparable :
    ¬ LipschitzStronger (inferInstance : MetricSpace Segment) quarterMetric ∧
    ¬ LipschitzStronger quarterMetric (inferInstance : MetricSpace Segment) := by
  refine ⟨p252_l15.2, ?_⟩
  rintro ⟨k, positive, controls⟩
  refine p252_l15.2 ⟨k, positive, fun x y => ?_⟩
  have estimate : dist (quarter x) (quarter y) ≤ k * dist (quarter (quarter x))
      (quarter (quarter y)) := controls (quarter x) (quarter y)
  rwa [p252_l25 x, p252_l25 y] at estimate
abbrev NeitherQuarterCircleDistanceLipschitzDominatesTheOther := example_13_3_4_incomparable

end OSearcoid.MetricSpaces.Chapter13
