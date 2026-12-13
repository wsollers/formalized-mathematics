import Bruckner.ElementaryRealAnalysis.Chapter04.SetExercisesClassification
import Bruckner.ElementaryRealAnalysis.Chapter13.MetricConvergence
import Bruckner.ElementaryRealAnalysis.Chapter13.MetricExamples
import Bruckner.ElementaryRealAnalysis.Chapter13.MetricSets

/-! §13.5. Unit distance off the diagonal implies discrete topology, but
the reciprocal subspace has discrete topology without that distance law. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set Filter
open scoped Topology

variable {X : Type*}

section Discrete

variable [MetricSpace X] (hd : ∀ x y : X, x ≠ y → dist x y = 1)
include hd

theorem example_13_18_1 (x : X) : Metric.ball x 1 = {x} :=
  Set.ext fun y => Metric.mem_ball.trans (note_295 hd y x)

abbrev DiscreteOpenUnitBall := @example_13_18_1

theorem example_13_18_2 (x : X) : IsolatedIn x univ := by
  apply (p839_l18_iff x univ).mpr
  exact ⟨Metric.ball x 1, ⟨Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one⟩,
    (inter_univ _).trans (example_13_18_1 hd x)⟩

abbrev DiscretePointsAreIsolated := @example_13_18_2

private theorem unitDistanceBound (x y : X) : dist x y ≤ 1 := by
  by_cases he : x = y
  · simp [he]
  · exact (hd x y he).le

theorem example_13_18_3 (x : X) : Metric.closedBall x 1 = univ :=
  eq_univ_of_forall fun y => Metric.mem_closedBall.mpr (unitDistanceBound hd y x)

abbrev DiscreteClosedUnitBall := @example_13_18_3

theorem example_13_18_4 (A : Set X) : IsOpen A ∧ IsClosed A := by
  letI : DiscreteTopology X :=
    DiscreteTopology.of_forall_le_dist zero_lt_one (fun x y h => (hd x y h).ge)
  exact ⟨isOpen_discrete A, isClosed_discrete A⟩

abbrev DiscreteSubsetsAreClopen := @example_13_18_4

theorem example_13_18_5 : Bornology.IsBounded (Set.univ : Set X) :=
  Metric.isBounded_iff.mpr ⟨1, fun ⦃x⦄ _ ⦃y⦄ _ => unitDistanceBound hd x y⟩

abbrev UnitDistanceSpaceIsBounded := @example_13_18_5

theorem example_13_18_6 {x : X} {A : Set X} (hx : x ∈ A) :
    OpenNeighborhoodOf x A :=
  ⟨(example_13_18_4 hd A).1, hx⟩

abbrev DiscreteMembershipGivesOpenNeighborhood := @example_13_18_6

theorem example_13_18_7 (x : X) {ε : ℝ} (hε : 0 < ε) :
    Metric.ball x ε = {x} ∨ Metric.ball x ε = univ := by
  rcases le_or_gt ε 1 with h | h
  · left
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr (Metric.mem_ball_self hε))
    rw [← example_13_18_1 hd x]
    exact Metric.ball_subset_ball h
  · exact Or.inr (eq_univ_of_forall fun y =>
      Metric.mem_ball.mpr ((unitDistanceBound hd y x).trans_lt h))

abbrev DiscreteBallDichotomy := @example_13_18_7

theorem example_13_18_8 (A : Set X) :
    interior A = A ∧ closure A = A ∧ frontier A = ∅ := by
  obtain ⟨ho, hc⟩ := example_13_18_4 hd A
  exact ⟨ho.interior_eq, hc.closure_eq, by rw [ho.frontier_eq, hc.closure_eq, sdiff_self]⟩

abbrev DiscreteInteriorClosureAndBoundary := @example_13_18_8

theorem example_13_18_9 (x : X) : ¬ AccPt x (𝓟 (Set.univ : Set X)) :=
  (example_13_18_2 hd x).2

abbrev DiscreteSpaceHasNoAccumulationPoints := @example_13_18_9

theorem example_13_18_10 (A : Set X) : Dense A ↔ A = univ := by
  rw [dense_iff_closure_eq, (example_13_18_4 hd A).2.closure_eq]

abbrev DiscreteDensityRequiresEverything := @example_13_18_10

theorem example_13_18_11 [Nontrivial X] (x : X) :
    closure (Metric.ball x 1) ≠ Metric.closedBall x 1 := by
  rw [example_13_18_1 hd, isClosed_singleton.closure_eq, example_13_18_3 hd]
  obtain ⟨y, hy⟩ := exists_ne x
  intro he
  exact hy (mem_singleton_iff.mp (he.symm.subset (mem_univ y)))

abbrev DiscreteUnitBallClosureMissesOtherPoints := @example_13_18_11

end Discrete

private theorem existsUnitDistance (X : Type*) :
    ∃ m : MetricSpace X, ∀ x y : X, x ≠ y → @dist X m.toDist x y = 1 := by
  classical
  exact ⟨metricOfLaws (example_13_3 X), fun _ _ h => if_neg h⟩

/-- The positive reciprocal sequence is also a set which changes its
closedness when the underlying real line receives unit distance. -/
theorem p842_l21 :
    (¬ Bornology.IsBounded (Set.univ : Set ℝ) ∧ ¬ IsClosed (range unitFraction13)) ∧
    ∃ m : MetricSpace ℝ, @Bornology.IsBounded ℝ m.toBornology univ ∧
      @IsClosed ℝ m.toUniformSpace.toTopologicalSpace (range unitFraction13) := by
  obtain ⟨m, hd⟩ := existsUnitDistance ℝ
  exact ⟨⟨NormedSpace.unbounded_univ ℝ ℝ, Chapter04.note_74.2⟩,
    m, @example_13_18_5 ℝ m hd, (@example_13_18_4 ℝ m hd _).2⟩

abbrev BoundednessAndClosednessCanChangeWithMetric := p842_l21

theorem p843_l06 (d₁ d₂ : MetricSpace X)
    (h : ∀ G : Set X, IsOpen[d₁.toUniformSpace.toTopologicalSpace] G ↔
      IsOpen[d₂.toUniformSpace.toTopologicalSpace] G) :
    d₁.toUniformSpace.toTopologicalSpace = d₂.toUniformSpace.toTopologicalSpace ∧
      ∀ (u : ℕ → X) (x : X),
        Tendsto u atTop (@nhds X d₁.toUniformSpace.toTopologicalSpace x) ↔
        Tendsto u atTop (@nhds X d₂.toUniformSpace.toTopologicalSpace x) := by
  have he := TopologicalSpace.ext_iff.mpr h
  exact ⟨he, fun _ _ => by rw [he]⟩

abbrev EqualOpenSetsGiveIdenticalSequenceLimits := @p843_l06

private theorem noInjectiveLimit [MetricSpace X]
    (hd : ∀ x y : X, x ≠ y → dist x y = 1) {u : ℕ → X} (hu : Function.Injective u) (x : X) :
    ¬ Tendsto u atTop (𝓝 x) := by
  intro ht
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((exercise_13_4_1 hd u x).mp ht)
  exact Nat.ne_of_lt (Nat.lt_succ_self N)
    (hu ((hN N le_rfl).trans (hN (N + 1) (Nat.le_succ N)).symm))

theorem p843_l09 :
    (Tendsto unitFraction13 atTop (𝓝 0) ∧ ¬ IsOpen (range unitFraction13)ᶜ) ∧
    ∃ m : MetricSpace ℝ, IsOpen[m.toUniformSpace.toTopologicalSpace] (range unitFraction13)ᶜ ∧
      ∀ x : ℝ, ¬ Tendsto unitFraction13 atTop (@nhds ℝ m.toUniformSpace.toTopologicalSpace x) := by
  obtain ⟨m, hd⟩ := existsUnitDistance ℝ
  have ha : StrictAnti unitFraction13 := by
    intro i j hij
    unfold unitFraction13
    exact one_div_lt_one_div_of_lt (by positivity) (add_lt_add_left (Nat.cast_lt.mpr hij) _)
  exact ⟨⟨unitFraction13_tendsto, fun h => Chapter04.note_74.2 (isOpen_compl_iff.mp h)⟩,
    m, (@example_13_18_4 ℝ m hd _).1, @noInjectiveLimit ℝ m hd _ ha.injective⟩

abbrev ChangingMetricCanDestroySequenceConvergence := p843_l09

abbrev p843_l24 := ↥(range unitFraction13)

abbrev PositiveReciprocalSpace := p843_l24

private theorem discreteReciprocals : DiscreteTopology PositiveReciprocalSpace :=
  discreteTopology_of_noAccPts fun x hx ha => Chapter04.note_74.1 x hx (mem_derivedSet.mpr ha)

theorem exercise_13_5_3_a (x : PositiveReciprocalSpace) : IsolatedIn x univ := by
  letI := discreteReciprocals
  exact (p839_l18_iff x univ).mpr
    ⟨{x}, ⟨isOpen_discrete _, mem_singleton _⟩, inter_univ _⟩

abbrev EveryPositiveReciprocalIsIsolated := exercise_13_5_3_a

theorem exercise_13_5_3_b (A : Set PositiveReciprocalSpace) : IsOpen A ∧ IsClosed A := by
  letI := discreteReciprocals
  exact ⟨isOpen_discrete A, isClosed_discrete A⟩

abbrev AllReciprocalSubsetsAreClopen := exercise_13_5_3_b

/-- The relative distance from 1 to 1/2 changes, but the open sets do not. -/
theorem p843_l06_distinct :
    ∃ m : MetricSpace PositiveReciprocalSpace,
      (∃ x y : PositiveReciprocalSpace, @dist _ m.toDist x y ≠ dist x y) ∧
      ∀ G : Set PositiveReciprocalSpace, IsOpen G ↔ IsOpen[m.toUniformSpace.toTopologicalSpace] G := by
  obtain ⟨m, hd⟩ := existsUnitDistance PositiveReciprocalSpace
  let x : PositiveReciprocalSpace := ⟨unitFraction13 0, mem_range_self 0⟩
  let y : PositiveReciprocalSpace := ⟨unitFraction13 1, mem_range_self 1⟩
  have hxy : dist x y = 1 / 2 := by
    rw [Subtype.dist_eq, Real.dist_eq]
    norm_num [x, y, unitFraction13]
  have hn : x ≠ y := by
    intro he
    rw [he, dist_self] at hxy
    norm_num at hxy
  refine ⟨m, ⟨x, y, ?_⟩, fun G => ⟨fun _ => (@example_13_18_4 _ m hd G).1,
    fun _ => (exercise_13_5_3_b G).1⟩⟩
  rw [hd x y hn, hxy]
  norm_num

abbrev DistinctMetricsCanHaveIdenticalOpenSets := p843_l06_distinct

theorem exercise_13_5_3_c (A : Set PositiveReciprocalSpace) : frontier A = ∅ := by
  obtain ⟨ho, hc⟩ := exercise_13_5_3_b A
  rw [ho.frontier_eq, hc.closure_eq, sdiff_self]

abbrev ReciprocalSubsetsHaveEmptyFrontier := exercise_13_5_3_c

theorem exercise_13_5_3_d (A : Set PositiveReciprocalSpace) : Dense A ↔ A = univ := by
  rw [dense_iff_closure_eq, (exercise_13_5_3_b A).2.closure_eq]

abbrev OnlyFullReciprocalSpaceIsDense := exercise_13_5_3_d

theorem exercise_13_5_3_e (A : Set PositiveReciprocalSpace) : IsNowhereDense A ↔ A = ∅ := by
  obtain ⟨ho, hc⟩ := exercise_13_5_3_b A
  rw [IsNowhereDense, hc.closure_eq, ho.interior_eq]

abbrev OnlyEmptyReciprocalSubsetIsNowhereDense := exercise_13_5_3_e

abbrev p844_l18 [MetricSpace X] (u : ℕ → X) := Bornology.IsBounded (range u)

abbrev MetricSequenceBounded := @p844_l18

theorem p844_l19 (u : ℕ → ℝ) (h : MetricSequenceBounded u) :
    ∃ x : ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 x) := by
  obtain ⟨x, _, hsub⟩ := tendsto_subseq_of_bounded h (x := u) (fun n => mem_range_self n)
  exact ⟨x, hsub⟩

abbrev BoundedRealSequenceHasConvergentSubsequence := p844_l19

/-- Note 307 (PDF 953): use the injective enumeration of a discrete space. -/
theorem note_307 [MetricSpace X] (hd : ∀ x y : X, x ≠ y → dist x y = 1)
    {u : ℕ → X} (hu : Function.Injective u) :
    MetricSequenceBounded u ∧ ∀ φ : ℕ → ℕ, StrictMono φ →
      ∀ x : X, ¬ Tendsto (u ∘ φ) atTop (𝓝 x) :=
  ⟨(example_13_18_5 hd).subset (subset_univ _),
    fun _ hφ => noInjectiveLimit hd (hu.comp hφ.injective)⟩

abbrev InjectiveDiscreteSequenceHasNoConvergentSubsequence := @note_307

theorem exercise_13_5_7 :
    ∃ (m : MetricSpace ℕ) (u : ℕ → ℕ), @Bornology.IsBounded ℕ m.toBornology (range u) ∧
      ∀ φ : ℕ → ℕ, StrictMono φ → ∀ x : ℕ,
        ¬ Tendsto (u ∘ φ) atTop (@nhds ℕ m.toUniformSpace.toTopologicalSpace x) := by
  obtain ⟨m, hd⟩ := existsUnitDistance ℕ
  exact ⟨m, id, @note_307 ℕ m hd id Function.injective_id⟩

abbrev BoundedMetricSequenceWithoutConvergentSubsequence := exercise_13_5_7

theorem exercise_13_5_8_counterexample :
    ∃ (X : Type) (m : MetricSpace X), letI := m;
      ∃ x : X, closure (Metric.ball x 1) ≠ Metric.closedBall x 1 := by
  obtain ⟨m, hd⟩ := existsUnitDistance ℕ
  exact ⟨ℕ, m, 0, @example_13_18_11 ℕ m hd inferInstance 0⟩

abbrev ClosedUnitBallNeedNotBeClosureOfOpenBall := exercise_13_5_8_counterexample

end Bruckner.ElementaryRealAnalysis.Chapter13
