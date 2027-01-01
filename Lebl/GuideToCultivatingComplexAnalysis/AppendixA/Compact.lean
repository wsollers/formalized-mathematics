import Lebl.GuideToCultivatingComplexAnalysis.AppendixA.Sequences
import Lebl.GuideToCultivatingComplexAnalysis.AppendixA.Cauchy
import Lebl.GuideToCultivatingComplexAnalysis.AppendixA.OpenCovers
import Lebl.BasicAnalysis1.Chapter07.CompactExamples

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.AppendixA
open Lebl.BasicAnalysis1.Chapter07 Set Metric Filter
variable {X : Type*} [MetricSpace X] {K : Set X}

theorem p250_l24 {n : ℕ} {u : ℕ → E n} (h : CauchySeq u) (k : Fin n) :
    CauchySeq (fun j => u j k) := by
  refine Metric.cauchySeq_iff.mpr fun ε p => ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp h ε p
  refine ⟨N, fun i hi j hj => ?_⟩
  rw [Real.dist_eq]
  exact (p248_l25 _ _ _).trans_lt (hN i hi j hj)
abbrev CauchyCoordinates := @p250_l24 -- 250:23-43

theorem proposition_A_4_4 (n : ℕ) : CompleteSpace (E n) := by
  apply definition_7_4_3.mpr
  intro u hu
  exact (p247_l70 u).mpr fun i => cauchySeq_tendsto_of_complete (p250_l24 hu i)
abbrev EuclideanCompleteByCoordinates := @proposition_A_4_4 -- 250:15-45

abbrev proposition_A_4_15 := @exercise_7_4_10
abbrev NestedNonemptyCompacts := @proposition_A_4_15 -- 255:53-256:8

theorem p256_l03 (s : ℕ → Set X) (c : ∀ n, IsCompact (s n))
    (d : ∀ n, s (n+1) ⊆ s n) (e : (⋂ n, s n) = ∅) : ∃ n, s n = ∅ := by
  by_contra! h
  have k := exercise_7_4_10 s c h d
  exact k.ne_empty e
abbrev EmptyStageOfNestedFamily := @p256_l03 -- 256:3-8

theorem example_A_4_16 [Infinite X] (d : DiscreteDistances X) (K : Set X) :
    CompleteSpace X ∧ (IsClosed K ∧ definition_7_1_12 K) ∧ (IsCompact K ↔ K.Finite) ∧
    ∀ {ι : Type*} (U : ι → Set X), Covered K U →
      ∀ δ ∈ Ioo (0 : ℝ) 1, NumberFor K U δ := by
  obtain ⟨c, b, k, _⟩ := example_7_4_15.{_,0} d K
  refine ⟨c, b, k, fun {_} U h δ t => ⟨t.1, fun x hx => ?_⟩⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (h.2 hx)
  refine ⟨i, (ball_subset_ball t.2.le).trans ?_⟩
  rw [discreteUnit d]
  exact singleton_subset_iff.mpr hi
abbrev DiscreteSpacesAllSmallRadii := @example_A_4_16 -- 256:9-16

theorem remark_A_4_17 {d : X → X → ℝ} (m : definition_7_1_1 d)
    (h : ∀ s, IsOpen s ↔ Opens d s) :
    (∀ s, IsCompact s ↔ CompactBy d s) ∧ (∀ u p, SeqLim u p ↔ LimBy d u p) ∧
    definition_7_1_1 chartDist ∧ (∀ s, IsOpen s ↔ Opens chartDist s) ∧
    (∃ u, CauchyBy chartDist u ∧ ¬CauchySeq u) ∧
    (CompleteSpace ℝ ∧ ¬∀ u, CauchyBy chartDist u → ∃ x, LimBy chartDist u x) := by
  obtain ⟨c, t, k⟩ := remark_7_4_16 m h
  exact ⟨c, t, exercise_7_4_19_a, exercise_7_4_19_b, k⟩
abbrev TopologyVersusCauchyStructure := @remark_A_4_17 -- 256:17-20

abbrev exercise_A_4_6_a := @exercise_7_4_3_a
abbrev DiscreteCauchySequencesConverge := @exercise_A_4_6_a -- 256:21-22

abbrev exercise_A_4_6_b := @exercise_7_4_3_b
abbrev DiscreteCompactIffFinite := @exercise_A_4_6_b -- 256:23-23

abbrev exercise_A_4_7 := @exercise_7_4_6
abbrev CompactImpliesComplete := @exercise_A_4_7 -- 256:24-25

abbrev exercise_A_4_8 := @exercise_7_4_9
abbrev RemetrizeRealsCompactly := @exercise_A_4_8 -- 256:26-26

abbrev exercise_A_4_9 := @exercise_7_4_8
abbrev ContinuousUnitBallNotCompact := @exercise_A_4_9 -- 256:27-31

abbrev p256_l30 := @p286_l12
abbrev UnitSeparatedPeaks := @p256_l30 -- 256:30-31

abbrev exercise_A_4_10 := @exercise_7_4_11
abbrev CompactQuadraticFamily := @exercise_A_4_10 -- 256:32-41

abbrev exercise_A_4_11 := @exercise_7_4_12
abbrev CompleteSpaceFiniteNetTest := @exercise_A_4_11 -- 256:42-46

theorem p256_l45 (K : Set X) : TotallyBounded K ↔
    ∀ ε > 0, ∃ t : Set X, t.Finite ∧ K ⊆ ⋃ y ∈ t, ball y ε :=
  Metric.totallyBounded_iff
abbrev TotalBoundednessByNets := @p256_l45 -- 256:43-46

abbrev exercise_A_4_12 := @exercise_7_4_13
abbrev IntegerCoverWithoutUniformRadius := @exercise_A_4_12 -- 257:3-4

abbrev exercise_A_4_13 := @exercise_7_4_14
abbrev BoundedTupleSubsequence := @exercise_A_4_13 -- 257:5-6

abbrev exercise_A_4_14 := @exercise_7_4_15
abbrev HausdorffSeparatesCompacts := @exercise_A_4_14 -- 257:7-11

abbrev exercise_A_4_15 := @exercise_7_4_17
abbrev IncompletenessObstructsHeineBorel := @exercise_A_4_15 -- 257:12-13

abbrev exercise_A_4_16 := @exercise_7_4_18
abbrev CompactnessIntrinsic := @exercise_A_4_16 -- 257:14-15

abbrev p257_l16 := @p287_l03
abbrev CompactClosureProperty := @p257_l16 -- 257:16-17

abbrev exercise_A_4_17 := @exercise_7_4_20
abbrev RelativeCompactnessCriterion := @exercise_A_4_17 -- 257:16-18

end Lebl.GuideToCultivatingComplexAnalysis.AppendixA
