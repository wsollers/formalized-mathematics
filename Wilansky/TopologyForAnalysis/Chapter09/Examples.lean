import Wilansky.TopologyForAnalysis.Chapter09.Boundaries
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter09
open Set Filter Topology Chapter02 Chapter03 ZeroAtInfty
open scoped BoundedContinuousFunction

variable {X : Type*} [PseudoMetricSpace X]

theorem example_9_1_2_discrete (unitGap : ∀ x y : X, x ≠ y → 1 ≤ dist x y) :
    CompleteSpace X := by
  refine ⟨fun {F} small => ?_⟩
  obtain ⟨proper, criterion⟩ := Metric.cauchy_iff.mp small
  obtain ⟨member, belongs, close⟩ := criterion 1 one_pos
  obtain ⟨x, inside⟩ := proper.nonempty_of_mem belongs
  refine ⟨x, le_trans (le_pure_iff.mpr (mem_of_superset belongs ?_)) (pure_le_nhds x)⟩
  exact fun y selected => by
    by_contra different
    exact (unitGap y x different).not_gt (close y selected x inside)
abbrev DiscreteDistanceComplete := @example_9_1_2_discrete

theorem example_9_1_2_reciprocals :
    letI metric := asSpace reciprocalMetric.1
    letI := metric.toUniformSpace
    letI := metric.toUniformSpace.toTopologicalSpace
    DiscreteTopology ℕ ∧ CauchySeq (id : ℕ → ℕ) ∧
      ¬ ∃ n : ℕ, Tendsto (id : ℕ → ℕ) atTop (𝓝 n) := by
  have approach : Tendsto reciprocal atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have small := approach.cauchySeq
  letI metric := asSpace reciprocalMetric.1
  letI := metric.toPseudoEMetricSpace
  letI := metric.toUniformSpace
  letI := metric.toUniformSpace.toTopologicalSpace
  have chart : Isometry reciprocal :=
    (@isometry_iff_dist_eq ℕ ℝ metric inferInstance reciprocal).mpr fun _ _ => rfl
  have discrete : DiscreteTopology ℕ := ⟨(@p035_l32 ℕ metric).symm.trans reciprocalDiscrete⟩
  refine ⟨discrete, (chart.isUniformInducing.cauchy_map_iff (F := map id atTop)).mp
    (by rw [map_id]; exact small), ?_⟩
  rintro ⟨n, limit⟩
  exact (reciprocalPositive n).ne (tendsto_nhds_unique approach
    ((chart.continuous.tendsto n).comp limit))
abbrev DiscreteReciprocalTailHasNoLimit := example_9_1_2_reciprocals

theorem example_9_1_2_tails :
    letI metric := asSpace reciprocalMetric.1
    letI := metric.toUniformSpace.toTopologicalSpace
    ∃ base : IsFilterBase (range (Ici : ℕ → Set ℕ)), CauchyBase base ∧
      ¬ ∃ n, BaseLimit base n := by
  letI metric := asSpace reciprocalMetric.1
  letI := metric.toUniformSpace
  letI := metric.toUniformSpace.toTopologicalSpace
  have base : IsFilterBase (range (Ici : ℕ → Set ℕ)) := by
    refine ⟨range_nonempty _, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact ⟨n, mem_Ici.mpr le_rfl⟩
    · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
      refine ⟨_, mem_range_self (max m n), fun k later => ?_⟩
      simpa only [mem_inter_iff, mem_Ici, max_le_iff] using later
  have generated : BaseFilter base = atTop := by
    ext U
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, inside⟩
      exact mem_of_superset (Ici_mem_atTop n) inside
    · intro eventually
      obtain ⟨n, tail⟩ := eventually_atTop.mp (show ∀ᶠ k in atTop, k ∈ U from eventually)
      exact ⟨_, mem_range_self n, fun _ later => tail _ later⟩
  obtain ⟨_, small, divergent⟩ := example_9_1_2_reciprocals
  refine ⟨base, (@problem_9_1_1_generated ℕ metric _ base).mpr ?_, ?_⟩
  · rw [generated]
    simpa only [CauchySeq, map_id] using small
  · rintro ⟨n, limit⟩
    change BaseFilter base ≤ 𝓝 n at limit
    rw [generated] at limit
    exact divergent ⟨n, tendsto_id'.mpr limit⟩
abbrev ReciprocalTailBaseCauchyWithoutLimit := example_9_1_2_tails

theorem p190_l41 {F : Filter X} (small : Cauchy F) :
    ∃ S ∈ F, Bornology.IsBounded S :=
  let ⟨S, member, close⟩ := (Metric.cauchy_iff.mp small).2 1 one_pos
  ⟨S, member, Metric.isBounded_iff.mpr
    ⟨1, fun x first y second => (close x first y second).le⟩⟩
abbrev CauchyFilterContainsBoundedSet := @p190_l41

theorem problem_9_1_102
    (criterion : ∀ S : Set X, IsClosed S → Bornology.IsBounded S → IsComplete S) :
    CompleteSpace X := by
  refine ⟨fun {F} small => ?_⟩
  obtain ⟨S, member, bounded⟩ := p190_l41 small
  obtain ⟨x, _, limit⟩ := criterion _ isClosed_closure
    (Metric.isBounded_closure_of_isBounded bounded) F small
    (le_principal_iff.mpr (mem_of_superset member subset_closure))
  exact ⟨x, limit⟩
abbrev BoundedClosedTestForCompleteness := @problem_9_1_102

theorem example_9_1_3 : CompleteSpace ℝ :=
  problem_9_1_102 fun _ closed bounded =>
    (Metric.isCompact_iff_isClosed_bounded.mpr ⟨closed, bounded⟩).isComplete
abbrev RealCompletenessFromCompactBalls := example_9_1_3

theorem p190_l44 (terms : ℕ → ℝ) : (∃ x, Tendsto terms atTop (𝓝 x)) ↔ equation_9_1_1 terms :=
  ⟨fun ⟨_, limit⟩ => (theorem_9_1_2 _).mpr limit.cauchySeq,
    theorem_9_1_3_sequences.mp example_9_1_3 terms⟩
abbrev RealSequenceInternalCriterion := p190_l44

theorem example_9_1_4 (A : Type*) [TopologicalSpace A] :
    CompleteSpace (A →ᵇ ℝ) ∧
    ∀ f g : A →ᵇ ℝ, dist f g = ⨆ x, |f x - g x| := by
  refine ⟨inferInstance, fun f g => ?_⟩
  simp only [BoundedContinuousFunction.dist_eq_iSup, Real.dist_eq]
abbrev CompleteBoundedContinuousFunctions := example_9_1_4

theorem p190_l55 {A : Type*} [TopologicalSpace A] {terms : ℕ → A →ᵇ ℝ}
    (small : CauchySeq terms) :
    ∃ f : A →ᵇ ℝ, TendstoUniformly (fun n => terms n) f atTop ∧
      ∀ x, CauchySeq (fun n => terms n x) ∧ Tendsto (fun n => terms n x) atTop (𝓝 (f x)) := by
  obtain ⟨f, limit⟩ := cauchySeq_tendsto_of_complete small
  have uniform := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp limit
  exact ⟨f, uniform, fun x => ⟨(uniform.tendsto_at x).cauchySeq, uniform.tendsto_at x⟩⟩
abbrev UniformLimitFromCauchyInSupNorm := @p190_l55

theorem example_9_1_5 [CompleteSpace X] : CompleteSpace (SeparationQuotient X) :=
  SeparationQuotient.completeSpace_iff.mpr inferInstance
abbrev IdentifyingZeroDistancesPreservesCompleteness := @example_9_1_5

theorem problem_9_1_5_metric {M : Type*} [MetricSpace M] {S : Set M} (complete : IsComplete S) :
    IsClosed S := complete.isClosed
abbrev CompleteMetricSubspacesClosed := @problem_9_1_5_metric

theorem problem_9_1_5_semimetric :
    letI zeroMetric := asSpace (example_2_2_2 Bool)
    letI := zeroMetric.toUniformSpace
    letI := zeroMetric.toUniformSpace.toTopologicalSpace
    IsComplete ({true} : Set Bool) ∧ ¬ IsClosed ({true} : Set Bool) := by
  letI zeroMetric := asSpace (example_2_2_2 Bool)
  letI := zeroMetric.toUniformSpace
  letI := zeroMetric.toUniformSpace.toTopologicalSpace
  refine ⟨isCompact_singleton.isComplete, fun closed => ?_⟩
  have adherent : false ∈ closure ({true} : Set Bool) :=
    (@Metric.mem_closure_iff Bool zeroMetric {true} false).mpr fun _ positive =>
      ⟨true, rfl, positive⟩
  rw [closed.closure_eq] at adherent
  cases (show false = true from adherent)
abbrev CompleteSingletonNeedNotBeClosed := problem_9_1_5_semimetric

theorem problem_9_1_6 [CompleteSpace X] {S : Set X} (closed : IsClosed S) :
    IsComplete S := closed.isComplete
abbrev CompletenessInheritedByClosedSets := @problem_9_1_6

theorem problem_9_1_7 {M : Type*} [MetricSpace M] [CompleteSpace M] (S : Set M) :
    IsComplete S ↔ IsClosed S := ⟨problem_9_1_5_metric, problem_9_1_6⟩
abbrev CompletenessExactlyClosedness := @problem_9_1_7

theorem problem_9_1_8_filter (zero : ∀ x y : X, dist x y = 0) (F : Filter X) (x : X) :
    F ≤ 𝓝 x := by
  intro U near
  obtain ⟨radius, positive, inside⟩ := Metric.mem_nhds_iff.mp near
  exact mem_of_superset univ_mem fun y _ => inside (Metric.mem_ball.mpr (by rwa [zero]))
abbrev ZeroDistanceAllPointsAreLimits := @problem_9_1_8_filter

theorem problem_9_1_8 (zero : ∀ x y : X, dist x y = 0) : CompleteSpace X := by
  refine ⟨fun {F} small => ?_⟩
  obtain ⟨point, _⟩ := small.1.nonempty_of_mem (univ_mem : univ ∈ F)
  exact ⟨point, problem_9_1_8_filter zero F point⟩
abbrev IndiscreteDistanceComplete := @problem_9_1_8

theorem problem_9_1_9 {terms : ℕ → X} (small : CauchySeq terms) :
    Bornology.IsBounded (range terms) := small.isBounded_range
abbrev CauchySequenceBounded := @problem_9_1_9

theorem problem_9_1_10 [Finite X] : CompleteSpace X :=
  (theorem_9_1_4.mp inferInstance).2
abbrev FiniteSemimetricComplete := @problem_9_1_10

theorem problem_9_1_11 {terms : ℕ → X} (small : CauchySeq terms) :
    ∃ select : ℕ → ℕ, StrictMono select ∧
      (∀ n, dist (terms (select n)) (terms (select (n+1))) < (1/2 : ℝ)^(n+1)) ∧
      Summable (fun n => dist (terms (select n)) (terms (select (n+1)))) := by
  obtain ⟨select, increasing, close⟩ := Metric.exists_subseq_bounded_of_cauchySeq terms small
    (fun n => (1/2 : ℝ)^(n+1)) (by intro; positivity)
  have steps (n : ℕ) : dist (terms (select n)) (terms (select (n+1))) < (1/2 : ℝ)^(n+1) :=
    (dist_comm ..).trans_lt (close n _ (increasing.monotone (Nat.le_succ n)))
  refine ⟨select, increasing, steps, Summable.of_nonneg_of_le (fun _ => dist_nonneg)
    (fun n => (steps n).le) ?_⟩
  exact (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))
abbrev SummableStepsSubsequence := @problem_9_1_11

theorem problem_9_1_201 :
    CompleteSpace C₀(ℕ, ℂ) ∧ (∀ f g : C₀(ℕ, ℂ), dist f g = ⨆ n, ‖f n - g n‖) ∧
    ∀ terms : ℕ → ℂ, Tendsto terms atTop (𝓝 0) ↔ ∃ f : C₀(ℕ, ℂ), ⇑f = terms := by
  refine ⟨inferInstance, fun f g => ?_, fun terms => ?_⟩
  · change dist f.toBCF g.toBCF = _
    rw [BoundedContinuousFunction.dist_eq_iSup]
    simp only [dist_eq_norm]
    rfl
  · rw [← cocompact_eq_atTop (α := ℕ)]
    constructor
    · exact fun limit => ⟨⟨⟨terms, continuous_of_discreteTopology⟩, limit⟩, rfl⟩
    · rintro ⟨f, rfl⟩
      exact zero_at_infty f
abbrev NullComplexSequencesComplete := problem_9_1_201

end Wilansky.TopologyForAnalysis.Chapter09
