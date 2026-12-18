import Lebl.GuideToCultivatingComplexAnalysis.AppendixA.Sequences
import Lebl.BasicAnalysis1.Chapter07.CompactExamples

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.AppendixA
open Lebl.BasicAnalysis1.Chapter07 Set Metric Filter
variable {X : Type*} [MetricSpace X] {K : Set X}

abbrev definition_A_4_1 := @definition_7_4_1
abbrev CauchyTailTest := @definition_A_4_1 -- 250:5-8

abbrev proposition_A_4_2 := @proposition_7_4_2
abbrev ConvergenceGivesCauchy := @proposition_A_4_2 -- 250:9-12

abbrev definition_A_4_3 := @definition_7_4_3
abbrev CompletenessBySequences := @definition_A_4_3 -- 250:13-14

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

abbrev p250_l46 := @p280_l12
abbrev ReciprocalsLoseLimit := @p250_l46 -- 250:46-51

abbrev proposition_A_4_5 := @proposition_7_4_6
abbrev CompletenessOfClosedSubspace := @proposition_A_4_5 -- 250:52-53

abbrev exercise_A_4_1 := @exercise_7_4_16
abbrev InheritCompleteness := @exercise_A_4_1 -- 250:54-55

abbrev example_A_4_6 := @proposition_7_4_5
abbrev UniformCompleteSegment := @example_A_4_6 -- 250:56-58

abbrev definition_A_4_7 := @definition_7_4_7
abbrev FiniteSubcoverCriterion := @definition_A_4_7 -- 251:4-13

abbrev p251_l12 := @p280_l35
abbrev AmbientOpenCover := @p251_l12 -- 251:12-13

abbrev example_A_4_8 := @example_7_4_8
abbrev CoverExamplesOnLine := @example_A_4_8 -- 251:14-24

abbrev exercise_A_4_2 := @exercise_7_4_1
abbrev CompactFiniteSet := @exercise_A_4_2 -- 251:25-26

abbrev exercise_A_4_3_a := @exercise_7_4_2_a
abbrev ReciprocalCoverFails := @exercise_A_4_3_a -- 251:27-28

abbrev exercise_A_4_3_b := @exercise_7_4_2_b
abbrev ReciprocalCoverWithZero := @exercise_A_4_3_b -- 251:29-29

abbrev exercise_A_4_4_a := @exercise_7_4_4_a
abbrev UnionOfFinitelyManyCompacts := @exercise_A_4_4_a -- 251:30-31

abbrev exercise_A_4_4_b := @exercise_7_4_4_b
abbrev InfiniteUnionMayFail := @exercise_A_4_4_b -- 251:32-32

abbrev proposition_A_4_9_counterexample := @proposition_7_4_9_counterexample
abbrev CompactButNoCenter := @proposition_A_4_9_counterexample -- 251:33-34

abbrev proposition_A_4_9_corrected := @proposition_7_4_9_corrected
abbrev CompactBoundInNonemptySpace := @proposition_A_4_9_corrected -- 251:33-252:18

abbrev p251_l35 := @p281_l03
abbrev OneBallCoversCompact := @p251_l35 -- 251:35-252:6

abbrev p252_l07 := @p281_l17
abbrev MissingClosurePointCover := @p252_l07 -- 252:7-18

abbrev p252_l38 := @p281_l53
abbrev IncompleteUnitInterval := @p252_l38 -- 252:35-39

abbrev p252_l39 := @p282_l03
abbrev NoncompactContinuousFunctionBall := @p252_l39 -- 252:39-44

abbrev p252_l45 := @p282_l16
abbrev InSetSubsequenceProperty := @p252_l45 -- 252:45-48

abbrev lemma_A_4_10 := @lemma_7_4_10
abbrev UniformCoverRadius := @lemma_A_4_10 -- 253:3-32

abbrev p253_l08 := @p282_l26
abbrev CentersAvoidEachPoint := @p253_l08 -- 253:8-18

abbrev p253_l14 := @p283_l12
abbrev NestHalfBalls := @p253_l14 -- 253:12-29

abbrev p253_l33 := @p282_l39
abbrev TwoGridRadii := @p253_l33 -- 253:33-45

abbrev theorem_A_4_11 := @theorem_7_4_11
abbrev CompactnessBySubsequences := @theorem_A_4_11 -- 253:46-254:48

abbrev p253_l48 := @p283_l14
abbrev FiniteVisitObstruction := @p253_l48 -- 253:48-254:10

abbrev p253_l51 := @p282_l55
abbrev LebesgueCoverNumber := @p253_l51 -- 253:51-51

abbrev p254_l11 := @p283_l28
abbrev RecurrentPointOfSequence := @p254_l11 -- 254:11-13

theorem p254_l13 {u : ℕ → X} (c : IsCompact K) (h : ∀ n, u n ∈ K) :
    ∃ x ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ j, dist (u (φ j)) x < recip j) ∧ SeqLim (u ∘ φ) x := by
  obtain ⟨x, hx, ψ, m, t⟩ := c.tendsto_subseq h
  obtain ⟨θ, e, d⟩ := extraction_forall_of_eventually
    (P := fun j k => dist (u (ψ k)) x < recip j)
    (fun j => t.eventually (ball_mem_nhds x (recipPos j)))
  exact ⟨x, hx, ψ ∘ θ, m.comp e, d, t.comp e.tendsto_atTop⟩
abbrev ReciprocalSubsequenceRate := @p254_l13 -- 254:13-17

abbrev p254_l21 := @p284_l12
abbrev EnlargeSeparatedCenters := @p254_l21 -- 254:18-42

abbrev p254_l43 := @p283_l47
abbrev NoCauchySubsequence := @p254_l43 -- 254:43-48

theorem p254_l49 {u : ℕ → ℝ} (h : definition_7_1_12 (range u)) :
    ∃ x, ∃ φ : ℕ → ℕ, StrictMono φ ∧ SeqLim (u ∘ φ) x := by
  obtain ⟨x, _, k⟩ := tendsto_subseq_of_bounded (x := u) (boundBridge.mp h)
    (fun i => mem_range_self i)
  exact ⟨x, k⟩
abbrev BoundedRealSubsequence := @p254_l49 -- 254:49-50

abbrev example_A_4_12 := @example_7_4_12
abbrev SegmentSequentialAndCoverCompactness := @example_A_4_12 -- 254:49-255:5

abbrev proposition_A_4_13 := @proposition_7_4_13
abbrev ClosedSubsetOfCompact := @proposition_A_4_13 -- 255:6-12

abbrev theorem_A_4_14 := @theorem_7_4_14
abbrev CompactEuclideanSets := @theorem_A_4_14 -- 255:13-49

theorem p255_l18 {K : Set ℝ} (c : IsClosed K) (b : definition_7_1_12 K) :
    IsCompact K := by
  obtain ⟨_, _, _, i, k⟩ := p284_l36 b
  exact k.of_isClosed_subset c i
abbrev ClosedBoundedRealSet := @p255_l18 -- 255:18-20

theorem p255_l21 {K : Set (E 2)} (b : definition_7_1_12 K) :
    (∃ a b : Fin 2 → ℝ, K ⊆ {x | ∀ i, x i ∈ Icc (a i) (b i)}) ∧
    ∀ a b : Fin 2 → ℝ, IsCompact {x : E 2 | ∀ i, x i ∈ Icc (a i) (b i)} := by
  obtain ⟨p, r, h⟩ := b
  constructor
  · refine ⟨fun i => p i - r, fun i => p i + r, fun x hx i => ?_⟩
    have d := abs_le.mp ((p248_l25 p x i).trans (h x hx))
    exact ⟨by linarith [d.2], by linarith [d.1]⟩
  intro a b
  let e : E 2 ≃ₜ (Fin 2 → ℝ) := PiLp.homeomorph 2 _
  have c : IsCompact (univ.pi (fun i => Icc (a i) (b i))) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have t : {x : E 2 | ∀ i, x i ∈ Icc (a i) (b i)} =
      e.symm '' (univ.pi (fun i => Icc (a i) (b i))) := by
    ext x
    constructor
    · exact fun hx => ⟨e x, fun i _ => hx i, e.symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩ i
      exact hy i (mem_univ i)
  rw [t]
  exact c.image e.symm.continuous
abbrev CompactEuclideanRectangles := @p255_l21 -- 255:21-49

theorem p255_l29 {a b c d : ℝ} {u : ℕ → E 2}
    (h : ∀ n, u n 0 ∈ Icc a b ∧ u n 1 ∈ Icc c d) :
    ∃ x ∈ Icc a b, ∃ y ∈ Icc c d, ∃ φ ψ : ℕ → ℕ, StrictMono φ ∧ StrictMono ψ ∧
      SeqLim (fun j => u (φ j) 0) x ∧ SeqLim (fun j => u (φ (ψ j)) 1) y ∧
      SeqLim (u ∘ (φ ∘ ψ)) (WithLp.toLp 2 ![x,y]) := by
  obtain ⟨x, hx, φ, m, t⟩ := isCompact_Icc.tendsto_subseq
    (x := fun n => u n 0) (fun n => (h n).1)
  obtain ⟨y, hy, ψ, l, s⟩ := isCompact_Icc.tendsto_subseq
    (x := fun n => u (φ n) 1) (fun n => (h (φ n)).2)
  refine ⟨x, hx, y, hy, φ, ψ, m, l, t, s, proposition_7_3_9.mpr ?_⟩
  intro i
  fin_cases i
  · exact t.comp l.tendsto_atTop
  · exact s
abbrev RefineOncePerCoordinate := @p255_l29 -- 255:24-48

abbrev exercise_A_4_5 := @exercise_7_4_5
abbrev HeineBorelAllDimensions := @exercise_A_4_5 -- 255:50-52

abbrev proposition_A_4_15 := @exercise_7_4_10
abbrev NestedNonemptyCompacts := @proposition_A_4_15 -- 255:53-256:8

theorem p256_l03 (s : ℕ → Set X) (c : ∀ n, IsCompact (s n))
    (d : ∀ n, s (n+1) ⊆ s n) (e : (⋂ n, s n) = ∅) : ∃ n, s n = ∅ := by
  by_contra! h
  have k := exercise_7_4_10 s c (fun n => nonempty_iff_ne_empty.mpr (h n)) d
  exact k.ne_empty e
abbrev EmptyStageOfNestedFamily := @p256_l03 -- 256:3-8

theorem example_A_4_16 [Infinite X] (d : DiscreteDistances X) (K : Set X) :
    CompleteSpace X ∧ (IsClosed K ∧ definition_7_1_12 K) ∧ (IsCompact K ↔ K.Finite) ∧
    ∀ {ι : Type*} (U : ι → Set X), Covered K U →
      ∀ δ ∈ Ioo (0 : ℝ) 1, NumberFor K U δ := by
  obtain ⟨c, b, k, _⟩ := example_7_4_15 d K
  refine ⟨c, b, k, fun _ U h δ t => ⟨t.1, fun x hx => ?_⟩⟩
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
