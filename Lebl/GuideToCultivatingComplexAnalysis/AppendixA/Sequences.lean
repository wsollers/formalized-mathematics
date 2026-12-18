import Lebl.BasicAnalysis1.Chapter07.OtherDistances

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.AppendixA
open Lebl.BasicAnalysis1.Chapter07 Set

abbrev p231_l11 := @remark_7_3_8
abbrev PointwiseLimitsBeyondMetrics := @p231_l11 -- 231:9-12

abbrev definition_A_3_1 := @definition_7_3_1
abbrev BoundedRangeAndSubsequences := @definition_A_3_1 -- 245:24-246:6

abbrev definition_A_3_2 := @definition_7_3_2
abbrev LimitByTails := @definition_A_3_2 -- 246:9-15

abbrev p246_l16 := @p274_l36
abbrev ExistenceOfLimit := @p246_l16 -- 246:16-17

abbrev p246_l30 := @p274_l49
abbrev TailStartingAtSeven := @p246_l30 -- 246:18-30

abbrev proposition_A_3_3 := @proposition_7_3_3
abbrev UniqueMetricLimit := @proposition_A_3_3 -- 246:31-38

abbrev proposition_A_3_4 := @proposition_7_3_4
abbrev LimitGivesBound := @proposition_A_3_4 -- 246:40-40

abbrev proposition_A_3_5 := @proposition_7_3_5
abbrev VanishingUpperBound := @proposition_A_3_5 -- 246:41-47

abbrev proposition_A_3_6 := @proposition_7_3_6
abbrev SubsequencesAndFiniteShifts := @proposition_A_3_6 -- 246:48-51

abbrev exercise_A_3_1 := @exercise_7_3_3
abbrev BoundConvergentSequence := @exercise_A_3_1 -- 247:3-4

abbrev exercise_A_3_2 := @exercise_7_3_4
abbrev CharacterizeByErrorSequence := @exercise_A_3_2 -- 247:5-6

abbrev exercise_A_3_3 := @exercise_7_3_12
abbrev ProveBothTailRules := @exercise_A_3_3 -- 247:7-8

abbrev example_A_3_7 := @example_7_3_7
abbrev UniformConvergenceCriterion := @example_A_3_7 -- 247:9-13

abbrev exercise_A_3_4_a := @exercise_7_3_2_a
abbrev TruncatedRealMetric := @exercise_A_3_4_a -- 247:14-19

abbrev exercise_A_3_4_b := @exercise_7_3_2_b
abbrev TruncationPreservesLimits := @exercise_A_3_4_b -- 247:20-21

abbrev exercise_A_3_4_c := @exercise_7_3_2_c
abbrev TruncatedBoundWithoutSubsequence := @exercise_A_3_4_c -- 247:22-22

abbrev exercise_A_3_5 := @exercise_7_3_5
abbrev InjectiveIndices := @exercise_A_3_5 -- 247:23-26

abbrev exercise_A_3_6 := @exercise_7_3_6
abbrev ConstantDiscreteTail := @exercise_A_3_6 -- 247:27-29

abbrev p247_l30 := @p277_l50
abbrev DensityBySequences := @p247_l30 -- 247:30-31

abbrev exercise_A_3_7 := @exercise_7_3_7
abbrev CountableDenseEuclideanSet := @exercise_A_3_7 -- 247:30-32

abbrev p247_l33 := @p278_l03
abbrev ExtendedLineDistanceCases := @p247_l33 -- 247:33-60

abbrev exercise_A_3_8_a := @exercise_7_3_10_a
abbrev MetricWithInfiniteEndpoints := @exercise_A_3_8_a -- 247:61-61

abbrev exercise_A_3_8_b := @exercise_7_3_10_b
abbrev EscapeToUpperEndpoint := @exercise_A_3_8_b -- 247:62-63

abbrev exercise_A_3_8_c := @exercise_7_3_10_c
abbrev OrdinaryLimitsAreFiniteLimits := @exercise_A_3_8_c -- 247:64-65

abbrev exercise_A_3_9 := @exercise_7_3_13
abbrev AllSubsequencesHaveFurtherLimits := @exercise_A_3_9 -- 247:66-68

theorem p247_l70 {n : ℕ} (u : ℕ → E n) :
    (∃ p, SeqLim u p) ↔ ∀ i, ∃ t, SeqLim (fun j => u j i) t := by
  constructor
  · exact fun ⟨p, h⟩ i => ⟨p i, proposition_7_3_9.mp h i⟩
  intro h
  choose t ht using h
  exact ⟨WithLp.toLp 2 t, proposition_7_3_9.mpr ht⟩
abbrev AssembleCoordinateLimits := @p247_l70 -- 247:70-248:20

abbrev proposition_A_3_8 := @proposition_7_3_9
abbrev LimitTupleCoordinates := @proposition_A_3_8 -- 248:3-78

theorem p248_l25 {n : ℕ} (x y : E n) (k : Fin n) :
    |x k - y k| ≤ dist x y := by
  rw [(example_7_1_5 n).2, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum
    (f := fun i => (x i - y i)^2) (fun i _ => sq_nonneg _) (Finset.mem_univ k))
abbrev CoordinateDistanceBound := @p248_l25 -- 248:25-43

theorem p248_l46 {n : ℕ} [NeZero n] (x y : E n) {ε : ℝ} (p : 0 < ε)
    (h : ∀ k, |x k - y k| < ε / Real.sqrt n) : dist x y < ε := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [(example_7_1_5 n).2, Real.sqrt_lt (by positivity) p.le]
  calc
    _ < ∑ _ : Fin n, (ε / Real.sqrt n)^2 := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro i _
      rw [← sq_abs (x i - y i)]
      exact pow_lt_pow_left₀ (h i) (abs_nonneg _) (by decide)
    _ = ε^2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        div_pow, Real.sq_sqrt hn.le, mul_div_cancel₀ _ hn.ne']
abbrev JointCoordinateTolerance := @p248_l46 -- 248:44-77

abbrev example_A_3_9 := @example_7_3_10
abbrev RealAndImaginaryLimits := @example_A_3_9 -- 248:79-82

abbrev p248_l83 := @p278_l52
abbrev MaximumDistanceAttained := @p248_l83 -- 248:83-89

abbrev exercise_A_3_10_a := @exercise_7_3_14_a
abbrev IterateProductDistances := @exercise_A_3_10_a -- 248:90-91

abbrev exercise_A_3_10_b := @exercise_7_3_14_b
abbrev ThreeTupleMetricsSameLimits := @exercise_A_3_10_b -- 248:92-97

abbrev proposition_A_3_10 := @proposition_7_3_11
abbrev OpenSetsDetermineLimits := @proposition_A_3_10 -- 248:100-249:9

abbrev proposition_A_3_11 := @proposition_7_3_12
abbrev NoLimitOutsideClosedSet := @proposition_A_3_11 -- 249:11-17

abbrev proposition_A_3_12 := @proposition_7_3_13
abbrev SequentialClosure := @proposition_A_3_12 -- 249:20-28

theorem p249_l22 {X : Type*} [MetricSpace X] {A : Set X} {x : X} (h : x ∈ closure A) :
    ∃ u : ℕ → X, (∀ n, u n ∈ A ∧ dist x (u n) < 1 / ((n : ℝ) + 1)) ∧ SeqLim u x := by
  choose u a b using fun n : ℕ =>
    Metric.mem_closure_iff.mp h (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨u, fun n => ⟨a n, b n⟩, proposition_7_3_5.mpr
    ⟨_, fun n => ?_, tendsto_one_div_add_atTop_nhds_zero_nat⟩⟩
  exact (dist_comm _ _).trans_le (b n).le
abbrev ReciprocalApproximationFromWithin := @p249_l22 -- 249:22-25

abbrev exercise_A_3_11 := @exercise_7_3_1
abbrev LimitInAmbientClosure := @exercise_A_3_11 -- 249:29-32

abbrev exercise_A_3_12 := @exercise_7_3_8
abbrev NestedOpensAllowEscape := @exercise_A_3_12 -- 249:33-38

abbrev exercise_A_3_13 := @exercise_7_3_9
abbrev InfiniteVisitsToClosedSet := @exercise_A_3_13 -- 249:39-40

abbrev exercise_A_3_14 := @exercise_7_3_11
abbrev GrowingUnionBoundary := @exercise_A_3_14 -- 249:41-45

end Lebl.GuideToCultivatingComplexAnalysis.AppendixA
