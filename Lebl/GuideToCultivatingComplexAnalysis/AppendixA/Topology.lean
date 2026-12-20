import Lebl.BasicAnalysis1.Chapter07.Bases
import Mathlib.Analysis.Convex.PathConnected

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.AppendixA
open Lebl.BasicAnalysis1.Chapter07 Set
open scoped Topology
variable {X : Type*} [MetricSpace X]

abbrev definition_A_2_1 := @definition_7_2_1
abbrev TwoKindsOfBalls := @definition_A_2_1 -- 237:5-15

abbrev example_A_2_2 := @example_7_2_2
abbrev SymmetricIntervals := @example_A_2_2 -- 237:16-19

abbrev example_A_2_3 := @example_7_2_3
abbrev HalfBallAtEndpoint := @example_A_2_3 -- 237:20-27

abbrev definition_A_2_4 := @definition_7_2_4
abbrev OpenAndClosedCriteria := @definition_A_2_4 -- 237:28-33

abbrev p237_l34 := @p264_l43
abbrev OpenAroundPoint := @p237_l34 -- 237:34-34

theorem p237_l35 (x : X) (U : Set X) :
    U ∈ 𝓝 x ↔ ∃ V ⊆ U, p264_l43 x V := mem_nhds_iff
abbrev NeighborhoodContainsOpen := @p237_l35 -- 237:35-36

abbrev p237_l41 := @p265_l07
abbrev RadiiMayDependOnCenter := @p237_l41 -- 237:37-41

abbrev p238_l03 := @p264_l45
abbrev BoundaryAndDistanceCriteria := @p238_l03 -- 238:3-7

abbrev example_A_2_5 := @example_7_2_5
abbrev PositiveRaysAndHalfSegment := @example_A_2_5 -- 238:8-13

abbrev p238_l09 := @p265_l11_corrected
abbrev NegativeCenterRadius := @p238_l09 -- 238:9-9

theorem p238_l10 {r : ℝ} (h : 0 < r) :
    (Metric.ball (0 : ℝ) r ∩ Iio 0).Nonempty ∧
    (Metric.ball (1 : ℝ) r ∩ Ico 0 1).Nonempty := by
  rw [(example_7_2_2 0 r).1, (example_7_2_2 1 r).1]
  have p : 0 < min r 1 := lt_min h zero_lt_one
  have i := min_le_left r 1
  have j := min_le_right r 1
  exact ⟨⟨-r/2, ⟨by linarith, by linarith⟩, by show -r/2 < 0; linarith⟩,
    ⟨1 - min r 1 / 2, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
abbrev BothHalfSegmentEndpointsObstruct := @p238_l10 -- 238:10-13

abbrev proposition_A_2_6 := @proposition_7_2_6
abbrev LawsOfOpenSets := @proposition_A_2_6 -- 238:14-36

abbrev p238_l37 := @example_7_2_7
abbrev IntersectionLosesOpenness := @p238_l37 -- 238:37-39

abbrev proposition_A_2_7 := @proposition_7_2_8
abbrev LawsOfClosedSets := @proposition_A_2_7 -- 238:40-49

abbrev exercise_A_2_1 := @exercise_7_2_1
abbrev ComplementaryOperations := @exercise_A_2_1 -- 239:3-4

abbrev proposition_A_2_8 := @proposition_7_2_9
abbrev BallMarginAndClosedBall := @proposition_A_2_8 -- 239:7-21

abbrev exercise_A_2_2 := @exercise_7_2_2
abbrev ClosedDistanceSublevel := @exercise_A_2_2 -- 239:22-23

abbrev p239_l24 := @p266_l42
abbrev HalfSegmentChangesTopology := @p239_l24 -- 239:24-26

abbrev proposition_A_2_9 := @proposition_7_2_10
abbrev RealIntervalsAndRays := @proposition_A_2_9 -- 239:27-28

abbrev exercise_A_2_3 := @exercise_7_2_3
abbrev OpenAndClosedIntervals := @exercise_A_2_3 -- 239:29-30

abbrev proposition_A_2_10 := @proposition_7_2_11
abbrev RelativeOpenness := @proposition_A_2_10 -- 239:31-240:10

abbrev p240_l03 := @p267_l13
abbrev AmbientIntervalWitness := @p240_l03 -- 240:3-4

abbrev p240_l07 := @p267_l17
abbrev RelativeBallTrace := @p240_l07 -- 240:5-7

abbrev exercise_A_2_4 := @exercise_7_2_12
abbrev FindAmbientOpenSet := @exercise_A_2_4 -- 240:11-14

abbrev proposition_A_2_11 := @proposition_7_2_12
abbrev TransferThroughSubspaces := @proposition_A_2_11 -- 240:17-29

abbrev exercise_A_2_5 := @exercise_7_2_15
abbrev TransferThroughClosedSets := @exercise_A_2_5 -- 240:30-31

abbrev exercise_A_2_6 := @exercise_7_2_6
abbrev ClosedUnionPresentation := @exercise_A_2_6 -- 240:32-33

abbrev exercise_A_2_7 := @exercise_7_2_9
abbrev ComparableDistancesSameOpens := @exercise_A_2_7 -- 240:34-37

abbrev exercise_A_2_8_a := @exercise_7_2_13_a
abbrev BallClosureInClosedBall := @exercise_A_2_8_a -- 240:38-39

abbrev exercise_A_2_8_b := @exercise_7_2_13_b
abbrev StrictBallClosureInclusion := @exercise_A_2_8_b -- 240:40-40

abbrev exercise_A_2_9_counterexample := @exercise_7_2_16_counterexample
abbrev EmptyObstructionToBound := @exercise_A_2_9_counterexample -- 240:41-42

abbrev exercise_A_2_9_corrected := @exercise_7_2_16_corrected
abbrev BoundedEquivalentForInhabitedSpace := @exercise_A_2_9_corrected -- 240:41-42

abbrev exercise_A_2_10 := @exercise_7_2_18
abbrev CenteredBoxesGenerateTopology := @exercise_A_2_10 -- 241:3-7

theorem p241_l09 (S : Set X) (h : IsPathConnected S) : IsConnected S :=
  h.isConnected
abbrev PathsSufficeForConnectivity := @p241_l09 -- 241:9-11

theorem p241_l10 (S : Set ℝ) (h : S.OrdConnected) (n : S.Nonempty) :
    IsPathConnected S := (convex_iff_ordConnected.mpr h).isPathConnected n
abbrev RealIntervalPaths := @p241_l10 -- 241:9-10

abbrev definition_A_2_12 := @definition_7_2_13
abbrev ClopenCharacterization := @definition_A_2_12 -- 241:12-17

abbrev p241_l15 := @p268_l11
abbrev DisconnectedNonempty := @p241_l15 -- 241:14-17

abbrev p241_l18 := @p268_l15
abbrev SpacePartition := @p241_l18 -- 241:18-21

abbrev proposition_A_2_13 := @proposition_7_2_14
abbrev RelativeSeparation := @proposition_A_2_13 -- 241:22-242:11

abbrev p241_l36 := @p268_l30
abbrev AmbientOverlapAllowed := @p241_l36 -- 241:30-36

theorem p241_l37 (X : Type*) [MetricSpace X] :
    IsPreconnected (∅ : Set X) ∧ ¬IsConnected (∅ : Set X) ∧ ¬p268_l11 (∅ : Set X) :=
  ⟨isPreconnected_empty, p268_l12 X⟩
abbrev EmptySetConventions := @p241_l37 -- 241:37-40

abbrev p241_l38 := @p268_l45
abbrev UnitIsNeitherPrimeNorComposite := @p241_l38 -- 241:38-39

abbrev p241_l39 := @p268_l44
abbrev CountClopenSubsets := @p241_l39 -- 241:39-40

abbrev example_A_2_14 := @example_7_2_15
abbrev GapSeparatesRealSet := @example_A_2_14 -- 242:12-18

abbrev proposition_A_2_15 := @proposition_7_2_16
abbrev ConnectedRealSubsets := @proposition_A_2_15 -- 242:19-47

abbrev p242_l32 := @p269_l17
abbrev ContactWithSecondOpenSet := @p242_l32 -- 242:32-47

abbrev example_A_2_16 := @example_7_2_17
abbrev DiscretePairBall := @example_A_2_16 -- 242:48-50

abbrev exercise_A_2_11 := @exercise_7_2_4
abbrev DiscreteConnectivity := @exercise_A_2_11 -- 243:3-4

abbrev exercise_A_2_12 := @exercise_7_2_5
abbrev RationalSeparation := @exercise_A_2_12 -- 243:5-7

abbrev exercise_A_2_13 := @exercise_7_2_10
abbrev CommonPointUnion := @exercise_A_2_13 -- 243:8-11

abbrev definition_A_2_17 := @definition_7_2_18
abbrev CloseByIntersection := @definition_A_2_17 -- 243:16-21

theorem p243_l22 (A : Set X) : Dense A ↔ closure A = univ := dense_iff_closure_eq
abbrev DensityByClosure := @p243_l22 -- 243:22-22

abbrev proposition_A_2_18 := @proposition_7_2_19
abbrev ClosureProperties := @proposition_A_2_18 -- 243:23-28

abbrev example_A_2_19 := @example_7_2_20
abbrev CloseOpenUnitInterval := @example_A_2_19 -- 243:29-30

abbrev example_A_2_20 := @example_7_2_21
abbrev CloseInsidePositiveRay := @example_A_2_20 -- 243:31-34

theorem p243_l33 :
    IsClosed (Subtype.val ⁻¹' Ioc 0 1 : Set (Ioi (0 : ℝ))) ∧
    ∀ E : Set (Ioi (0 : ℝ)), IsClosed E → Subtype.val ⁻¹' Ioo 0 1 ⊆ E →
      (⟨1, mem_Ioi.mpr (zero_lt_one (α := ℝ))⟩ : Ioi (0 : ℝ)) ∈ E := by
  constructor
  · rw [← example_7_2_21]
    exact isClosed_closure
  intro E c h
  apply closure_minimal h c
  rw [example_7_2_21]
  exact ⟨zero_lt_one, le_rfl⟩
abbrev RelativeClosedSupersetsContainOne := @p243_l33 -- 243:33-34

abbrev proposition_A_2_21 := @proposition_7_2_22
abbrev ApproachFromWithin := @proposition_A_2_21 -- 243:37-244:10

theorem p244_l11 (A : Set X) : interior A = (closure Aᶜ)ᶜ :=
  interior_eq_compl_closure_compl
abbrev InaccessibleFromOutside := @p244_l11 -- 244:11-13

abbrev definition_A_2_22 := @definition_7_2_23
abbrev InteriorAndFrontier := @definition_A_2_22 -- 244:14-20

abbrev example_A_2_23 := @example_7_2_24
abbrev HalfOpenEndpoints := @example_A_2_23 -- 244:21-22

abbrev example_A_2_24 := @example_7_2_25
abbrev SingletonInDiscretePair := @example_A_2_24 -- 244:23-24

abbrev proposition_A_2_25 := @proposition_7_2_26
abbrev InteriorOpenBoundaryClosed := @proposition_A_2_25 -- 244:25-31

abbrev proposition_A_2_26 := @proposition_7_2_27
abbrev ApproachFromBothSides := @proposition_A_2_26 -- 244:35-46

abbrev corollary_A_2_27 := @corollary_7_2_28
abbrev FrontierIntersection := @corollary_A_2_27 -- 244:49-49

abbrev exercise_A_2_14_a := @exercise_7_2_7_a
abbrev BoundaryInsideClosedSet := @exercise_A_2_14_a -- 245:11-12

abbrev exercise_A_2_14_b := @exercise_7_2_7_b
abbrev BoundaryOutsideOpenSet := @exercise_A_2_14_b -- 245:13-13

abbrev exercise_A_2_15_a := @exercise_7_2_8_a
abbrev InteriorFixedPoints := @exercise_A_2_15_a -- 245:14-15

abbrev exercise_A_2_15_b := @exercise_7_2_8_b
abbrev InteriorMaximality := @exercise_A_2_15_b -- 245:16-16

abbrev exercise_A_2_16_a := @exercise_7_2_11_a
abbrev ClosureRemainsConnected := @exercise_A_2_16_a -- 245:17-18

abbrev exercise_A_2_16_b := @exercise_7_2_11_b
abbrev InteriorCanDisconnect := @exercise_A_2_16_b -- 245:19-20

abbrev exercise_A_2_17 := @exercise_7_2_14
abbrev InteriorUnionFormula := @exercise_A_2_17 -- 245:21-21

end Lebl.GuideToCultivatingComplexAnalysis.AppendixA
