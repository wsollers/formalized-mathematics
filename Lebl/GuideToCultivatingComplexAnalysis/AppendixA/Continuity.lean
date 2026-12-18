import Lebl.BasicAnalysis1.Chapter07.DerivativeOperator
import Lebl.BasicAnalysis1.Chapter07.Parameters
import Lebl.BasicAnalysis1.Chapter07.Limits

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.AppendixA
open Lebl.BasicAnalysis1.Chapter07 Set Metric Filter
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

abbrev definition_A_5_1 := @definition_7_5_1
abbrev MetricContinuityAtPoint := @definition_A_5_1 -- 257:21-26

abbrev p257_l27 := @p288_l13
abbrev ContinuityAtAllPoints := @p257_l27 -- 257:27-27

abbrev proposition_A_5_2 := @proposition_7_5_2
abbrev ContinuityBySequences := @proposition_A_5_2 -- 257:28-47

theorem p257_l41 {f : X → Y} {p : X} (h : ¬ContinuousAt f p) :
    ∃ ε > 0, ∃ u : ℕ → X, SeqLim u p ∧
      ∀ n, dist (u n) p < recip n ∧ ε ≤ dist (f (u n)) (f p) := by
  rw [definition_7_5_1] at h
  push Not at h
  obtain ⟨ε, e, k⟩ := h
  choose u a b using fun n => k _ (recipPos n)
  refine ⟨ε, e, u, ?_, fun n => ⟨a n, b n⟩⟩
  exact tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (a n).le) recipNull)
abbrev DiscontinuityAtReciprocalScales := @p257_l41 -- 257:41-46

abbrev example_A_5_3 := @example_7_5_3
abbrev ContinuousPlanarPolynomials := @example_A_5_3 -- 258:3-36

abbrev p258_l37 := @p288_l86
abbrev ContinuousMultivariatePolynomials := @p258_l37 -- 258:37-37

abbrev p258_l38 := @p288_l87
abbrev SliceContinuityIsNotEnough := @p258_l38 -- 258:38-40

abbrev exercise_A_5_1_a := @exercise_7_5_2_a
abbrev ContinuousRatioSlices := @exercise_A_5_1_a -- 258:41-47

theorem exercise_A_5_1_b : ¬Continuous (fun z : ℝ × ℝ => diagonalRatio z.1 z.2) :=
  fun h => exercise_7_5_2_b h.continuousAt
abbrev RatioFailsJointContinuity := @exercise_A_5_1_b -- 258:48-48

abbrev example_A_5_4 := @example_7_5_4
abbrev ContinuityOfComplexCoordinates := @example_A_5_4 -- 259:3-19

theorem proposition_A_5_5 (X : Type*) [MetricSpace X] :
    (∀ p : X, Continuous (fun x => dist x p)) ∧
    ∀ S : Set X, S.Nonempty →
      (∀ x : X, IsGLB (dist x '' S) (infDist x S)) ∧ Continuous (fun x => infDist x S) :=
  ⟨exercise_7_5_10_a, fun S s => ⟨fun _ => isGLB_infDist s, continuous_infDist_pt S⟩⟩
abbrev ContinuousPointAndSetDistances := @proposition_A_5_5 -- 259:20-38

theorem p259_l26 (p x y : X) : |dist x p - dist y p| ≤ dist x y :=
  abs_dist_sub_le x y p
abbrev ReverseDistanceInequality := @p259_l26 -- 259:26-28

theorem p259_l31 {S : Set X} (s : S.Nonempty) (x y : X) {ε : ℝ} (e : 0 < ε) :
    (∃ q ∈ S, dist y q < infDist y S + ε ∧ infDist x S ≤ dist x q) ∧
    |infDist x S - infDist y S| ≤ dist x y := by
  obtain ⟨q, h, r⟩ := (infDist_lt_iff (x := y) s).mp (lt_add_of_pos_right _ e)
  refine ⟨⟨q, h, r, infDist_le_dist_of_mem h⟩, ?_⟩
  simpa [Real.dist_eq] using (lipschitz_infDist_pt S).dist_le_mul x y
abbrev ApproximateAndCompareInfima := @p259_l31 -- 259:30-37

abbrev exercise_A_5_2_a := @exercise_7_5_9_a
abbrev KernelProducesContinuousFunctions := @exercise_A_5_2_a -- 259:39-46

abbrev exercise_A_5_2_b := @exercise_7_5_9_b
abbrev ContinuousIntegralTransform := @exercise_A_5_2_b -- 259:47-47

abbrev exercise_A_5_3 := @exercise_7_5_10_b
abbrev ContinuousDistanceOnProduct := @exercise_A_5_3 -- 259:48-50

abbrev exercise_A_5_4_a := @exercise_7_5_12_a
abbrev DifferentiationWithGraphDistance := @exercise_A_5_4_a -- 259:51-61

abbrev exercise_A_5_4_b := @exercise_7_5_12_b
abbrev DifferentiationWithSupDistance := @exercise_A_5_4_b -- 259:62-63

theorem p259_l63 (a r : ℝ) (h : 0 < r) :
    (∀ x, |Real.sin (r*(x-a)) / r| ≤ 1/r) ∧
    HasDerivAt (fun x => Real.sin (r*(x-a)) / r) 1 a := by
  constructor
  · intro x
    rw [abs_div, abs_of_pos h]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) h.le
  · simpa [h.ne'] using (((hasDerivAt_id' a).sub_const a).const_mul r).sin.div_const r
abbrev SmallSinesWithFixedDerivative := @p259_l63 -- 259:63-63

abbrev exercise_A_5_5_a := @exercise_7_5_17_a
abbrev IntegrableContinuousSections := @exercise_A_5_5_a -- 260:3-11

abbrev exercise_A_5_5_b := @exercise_7_5_17_b
abbrev ContinuousParameterSections := @exercise_A_5_5_b -- 260:12-12

abbrev exercise_A_5_5_c := @exercise_7_5_17_c
abbrev DiscontinuousAlongParabola := @exercise_A_5_5_c -- 260:13-13

abbrev exercise_A_5_5_d := @exercise_7_5_17_d
abbrev SectionIntegralJump := @exercise_A_5_5_d -- 260:14-16

abbrev p260_l17 := @p295_l43
abbrev DerivativeOfArctangent := @p260_l17 -- 260:17-25

abbrev p260_l27 := @p289_l28
abbrev InclusionLosesClosedness := @p260_l27 -- 260:27-29

abbrev lemma_A_5_6 := @lemma_7_5_5
abbrev ContinuousImageOfCompact := @lemma_A_5_6 -- 260:30-46

abbrev p260_l47 := @p289_l48
abbrev AbsoluteMinimum := @p260_l47 -- 260:47-49

abbrev p260_l50 := @p289_l51
abbrev AbsoluteMaximum := @p260_l50 -- 260:50-52

abbrev theorem_A_5_7 := @theorem_7_5_6
abbrev CompactExtremeValues := @theorem_A_5_7 -- 260:53-60

abbrev p260_l56 := @p290_l06
abbrev ApproachingBothExtrema := @p260_l56 -- 260:56-59

abbrev exercise_A_5_6_counterexample := @exercise_7_5_10_c_counterexample
abbrev EmptyCompactForbidsClosestPair := @exercise_A_5_6_counterexample -- 261:3-6

abbrev exercise_A_5_6_corrected := @exercise_7_5_10_c_corrected
abbrev MinimizeDistanceOnNonemptyCompacts := @exercise_A_5_6_corrected -- 261:3-6

abbrev exercise_A_5_7_a := @exercise_7_5_11_a
abbrev UniformDistanceOnCompactDomain := @exercise_A_5_7_a -- 261:7-17

abbrev exercise_A_5_7_b := @exercise_7_5_11_b
abbrev PointEvaluationContinuous := @exercise_A_5_7_b -- 261:18-19

abbrev lemma_A_5_8 := @lemma_7_5_7
abbrev NeighborhoodContinuityTest := @lemma_A_5_8 -- 261:24-262:18

theorem p261_l29 : ∃ f : ℝ → ℝ, ContinuousAt f 0 ∧ IsOpen (Iio (1 : ℝ)) ∧
    f 0 ∈ Iio 1 ∧ ¬IsOpen (f ⁻¹' Iio 1) := by
  let f := fun x : ℝ => if x ≤ 1 then (0 : ℝ) else 1
  refine ⟨f, definition_7_5_1.mpr ?_, isOpen_Iio, by simp [f], ?_⟩
  · refine fun ε p => ⟨1, zero_lt_one, fun x hx => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_lt] at hx
    simpa [f, hx.2.le] using p
  · intro o
    obtain ⟨r, p, i⟩ := Metric.isOpen_iff.mp o 1 (by simp [f])
    rw [(example_7_2_2 1 r).1] at i
    have t := i (show 1 + r/2 ∈ Ioo (1-r) (1+r) by constructor <;> linarith)
    simpa [f, show ¬1 + r/2 ≤ (1 : ℝ) by linarith] using t
abbrev LocalContinuityMayHaveNonopenPreimage := @p261_l29 -- 261:29-37

abbrev theorem_A_5_9 := @theorem_7_5_8
abbrev GlobalOpenPreimageTest := @theorem_A_5_9 -- 262:19-22

abbrev exercise_A_5_8 := @exercise_7_5_4
abbrev FromLocalToGlobalOpenness := @exercise_A_5_8 -- 262:23-25

abbrev example_A_5_10 := @example_7_5_9
abbrev PullbackOfClosedSets := @example_A_5_10 -- 262:26-28

abbrev p262_l29 := @p291_l10
abbrev ZeroAndSignSets := @p262_l29 -- 262:28-36

abbrev exercise_A_5_9_a := @exercise_7_5_1_a
abbrev ConnectedToCountingSpace := @exercise_A_5_9_a -- 262:37-39

abbrev exercise_A_5_9_b := @exercise_7_5_1_b
abbrev NonconstantCountingMap := @exercise_A_5_9_b -- 262:40-40

abbrev exercise_A_5_10_a := @exercise_7_5_3_a
abbrev ClosureAndContinuousImage := @exercise_A_5_10_a -- 262:41-43

abbrev exercise_A_5_10_b := @exercise_7_5_3_b
abbrev StrictClosureAndImage := @exercise_A_5_10_b -- 262:44-44

abbrev exercise_A_5_11 := @exercise_7_5_5
abbrev PreserveConnectedRange := @exercise_A_5_11 -- 262:45-46

abbrev exercise_A_5_12 := @exercise_7_5_6
abbrev IntermediateValuesOnConnectedSpaces := @exercise_A_5_12 -- 262:47-51

abbrev exercise_A_5_13 := @exercise_7_5_8
abbrev InvertCompactBijection := @exercise_A_5_13 -- 262:52-54

abbrev definition_A_5_11 := @definition_7_5_10
abbrev UniformRadiusCriterion := @definition_A_5_11 -- 263:6-11

abbrev p263_l12 := @p291_l38
abbrev UniformityImpliesContinuityOnly := @p263_l12 -- 263:12-13

abbrev theorem_A_5_12 := @theorem_7_5_11
abbrev UniformityOnCompactSpaces := @theorem_A_5_12 -- 263:14-37

abbrev p263_l40 := @p292_l74
abbrev LipschitzBoundWithRealConstant := @p263_l40 -- 263:38-45

abbrev example_A_5_13 := @example_7_5_13
abbrev LipschitzGivesUniformContinuity := @example_A_5_13 -- 263:38-46

theorem p263_l46 {f : X → Y} {k : ℝ} (h : Slope f k) :
    ∃ K > 0, Slope f K ∧ ∀ ε > 0, 0 < ε / K ∧
      ∀ x y, dist x y < ε / K → dist (f x) (f y) < ε := by
  have p : 0 < max k 1 := zero_lt_one.trans_le (le_max_right _ _)
  have m : Slope f (max k 1) := fun x y =>
    (h x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  refine ⟨_, p, m, fun ε e => ⟨div_pos e p, fun x y t => (m x y).trans_lt ?_⟩⟩
  rw [mul_comm]
  exact (lt_div_iff₀ p).mp t
abbrev ChoosePositiveLipschitzConstant := @p263_l46 -- 263:46-46

abbrev p263_l47 := @p292_l80
abbrev UniformButNotLipschitz := @p263_l47 -- 263:46-48

abbrev exercise_A_5_14 := @p292_l80
abbrev SquareRootOnUnitSegment := @exercise_A_5_14 -- 263:52-52

abbrev definition_A_5_14 := @definition_7_5_14
abbrev MetricClusterPoint := @definition_A_5_14 -- 264:8-9

abbrev definition_A_5_15 := @definition_7_5_15
abbrev PuncturedFunctionLimit := @definition_A_5_15 -- 264:10-22

abbrev p264_l23 := @p293_l13
abbrev NoLimitAtClusterPoint := @p264_l23 -- 264:23-23

abbrev proposition_A_5_16 := @proposition_7_5_16
abbrev UniquePuncturedLimit := @proposition_A_5_16 -- 264:26-28

abbrev exercise_A_5_19 := @exercise_7_5_14
abbrev EstablishLimitUniqueness := @exercise_A_5_19 -- 264:29-30

abbrev lemma_A_5_17 := @lemma_7_5_17
abbrev PuncturedLimitsBySequences := @lemma_A_5_17 -- 264:34-41

abbrev exercise_A_5_20 := @exercise_7_5_15
abbrev EstablishSequentialTest := @exercise_A_5_20 -- 264:42-43

abbrev p265_l03_counterexample := @p293_l33_counterexample
abbrev ClusterPointWithoutDomainValue := @p265_l03_counterexample -- 265:3-7

abbrev p265_l03_corrected := @p293_l33_corrected
abbrev CompareLimitWithDomainValue := @p265_l03_corrected -- 265:3-7

abbrev exercise_A_5_21 := @exercise_7_5_13
abbrev ClusterByPuncturedClosure := @exercise_A_5_21 -- 265:8-9

abbrev exercise_A_5_22_corrected := @exercise_7_5_16_corrected
abbrev ContinuityAtIncludedClusterPoint := @exercise_A_5_22_corrected -- 265:10-12

end Lebl.GuideToCultivatingComplexAnalysis.AppendixA
