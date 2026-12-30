import Lebl.GuideToCultivatingComplexAnalysis.AppendixA.SequenceLimits
import Lebl.BasicAnalysis1.Chapter07.OtherDistances

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.AppendixA
open Lebl.BasicAnalysis1.Chapter07 Set

abbrev p231_l11 := @remark_7_3_8
abbrev PointwiseLimitsBeyondMetrics := @p231_l11 -- 231:9-12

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
