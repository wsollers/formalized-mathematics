import Wilansky.TopologyForAnalysis.Chapter07.Clusters
import Wilansky.TopologyForAnalysis.Chapter05.Countability
import Wilansky.TopologyForAnalysis.Chapter05.CompactExamples

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter07
open Filter Set Topology TopologicalSpace Chapter03 Chapter04 Chapter05
variable {X : Type*} [TopologicalSpace X] {S : Set X} {x : X} {sequence : ℕ → X}

theorem theorem_7_1_2_ii :
    CountablyCompactSpace X ↔ ∀ sequence : ℕ → X, ∃ x, NetCluster sequence x := by
  simp [← isCountablyCompact_univ_iff, isCountablyCompact_iff_seq_clusterPt,
    NetCluster, p142_l43]
abbrev CountableCompactnessBySequences := @theorem_7_1_2_ii

theorem p143_l37 :
    IsCountablyCompact S ↔ ∀ sequence : ℕ → X, (∀ n, sequence n ∈ S) →
      ∃ x ∈ S, NetCluster sequence x := by
  refine ⟨fun compact sequence inside => compact.seq_clusterPt sequence (.of_forall inside), ?_⟩
  intro clusters
  apply IsCountablyCompact.of_seq_clusterPt
  intro sequence inside
  obtain ⟨start, tail⟩ := eventually_atTop.1 inside
  let shift := fun n : ℕ => start + n
  obtain ⟨point, member, cluster⟩ :=
    clusters (sequence ∘ shift) (fun n => tail _ (Nat.le_add_right start n))
  exact ⟨point, member, MapClusterPt.of_comp
    (show StrictMono shift from fun _ _ less => Nat.add_lt_add_left less _).tendsto_atTop cluster⟩
abbrev ClusterMustLieInside := @p143_l37

theorem problem_7_1_103_a (many : OmegaAccumulation x (range sequence)) :
    NetCluster sequence x := by
  rw [lemma_7_1_1, ← Nat.cofinite_eq_atTop]
  intro U near
  rw [frequently_cofinite_iff_infinite]
  apply Set.Infinite.of_image (f := sequence)
  apply (many U near).mono
  rintro _ ⟨inside, n, rfl⟩
  exact ⟨n, inside, rfl⟩
abbrev OmegaRangePointClusters := @problem_7_1_103_a

theorem problem_7_1_103_b : NetCluster (fun _ : ℕ => (0 : ℝ)) 0 ∧
    ¬ AccPt (0 : ℝ) (𝓟 (range (fun _ : ℕ => (0 : ℝ)))) := by
  refine ⟨tendsto_const_nhds.mapClusterPt, fun accumulates => ?_⟩
  exact Set.Infinite.of_accPt accumulates (by simp)
abbrev ConstantSequenceClusterNotAccumulation := problem_7_1_103_b

theorem injective_cluster_omega (distinct : Function.Injective sequence)
    (cluster : NetCluster sequence x) : OmegaAccumulation x (range sequence) := by
  intro U near
  have visits := (lemma_7_1_1 sequence).1 cluster U near
  rw [← Nat.cofinite_eq_atTop, frequently_cofinite_iff_infinite] at visits
  apply (visits.image distinct.injOn).mono
  rintro _ ⟨n, inside, rfl⟩
  exact ⟨inside, mem_range_self n⟩

theorem theorem_7_1_2_iii : CountablyCompactSpace X ↔
    ∀ S : Set X, S.Infinite → ∃ x, OmegaAccumulation x S := by
  rw [theorem_7_1_2_ii]
  constructor
  · intro clusters S infinite
    let enumeration := Set.Infinite.natEmbedding S infinite
    let sample : ℕ → X := Subtype.val ∘ enumeration
    obtain ⟨point, cluster⟩ := clusters sample
    have distinct : Function.Injective sample :=
      Subtype.val_injective.comp enumeration.injective
    refine ⟨point, fun U near => (injective_cluster_omega distinct cluster U near).mono ?_⟩
    rintro _ ⟨inside, n, rfl⟩
    exact ⟨inside, (enumeration n).property⟩
  · intro many sequence
    rcases (range sequence).finite_or_infinite with finite | infinite
    · obtain ⟨point, _, cluster⟩ := finite.isCompact.exists_mapClusterPt_of_frequently
        (l := atTop) (f := sequence) (.of_forall fun n => mem_range_self n)
      exact ⟨point, cluster⟩
    · obtain ⟨point, accumulates⟩ := many _ infinite
      exact ⟨point, problem_7_1_103_a accumulates⟩
abbrev CountableCompactnessByOmegaPoints := @theorem_7_1_2_iii

theorem theorem_7_1_2_iv [T1Space X] : CountablyCompactSpace X ↔
    ∀ S : Set X, S.Infinite → ∃ x, AccPt x (𝓟 S) := by
  simp only [theorem_7_1_2_iii, theorem_7_1_1]
abbrev CountableCompactnessByAccumulation := @theorem_7_1_2_iv

theorem example_7_1_3_a (a b : ℝ) : IsCountablyCompact (Icc a b) ∧
    ∀ S ⊆ Icc a b, S.Infinite → ∃ x ∈ Icc a b, AccPt x (𝓟 S) :=
  ⟨isCompact_Icc.isCountablyCompact, isCountablyCompact_iff_infinite_subset_has_accPt.1
    isCompact_Icc.isCountablyCompact⟩
abbrev RealIntervalBolzanoWeierstrass := example_7_1_3_a

theorem example_7_1_3_b (S : Set ℝ) : IsCountablyCompact S ↔ IsCompact S :=
  ⟨IsCountablyCompact.isCompact, IsCompact.isCountablyCompact⟩
abbrev RealCountableCompactness := example_7_1_3_b

abbrev p144_l04 (X : Type*) [TopologicalSpace X] := SeqCompactSpace X
abbrev SequentialCompactness := p144_l04

theorem p144_l09 (either : CompactSpace X ∨ SeqCompactSpace X) : CountablyCompactSpace X := by
  rcases either with compact | sequential <;> infer_instance
abbrev TwoRoutesToCountableCompactness := @p144_l09

theorem theorem_7_1_3 [FirstCountableTopology X] :
    SeqCompactSpace X ↔ CountablyCompactSpace X :=
  ⟨fun _ => inferInstance, fun _ => inferInstance⟩
abbrev FirstCountableCompactnessComparison := @theorem_7_1_3

theorem problem_7_1_4 [SeqCompactSpace X] : CountablyCompactSpace X := inferInstance
abbrev SequentialImpliesCountableCompactness := @problem_7_1_4

theorem problem_7_1_5 [Finite X] (sequence : ℕ → X) : ∃ x, NetCluster sequence x :=
  theorem_7_1_2_ii.1 inferInstance sequence
abbrev FiniteSpaceSequenceClusters := @problem_7_1_5

theorem problem_7_1_6 {M : Type*} [PseudoMetricSpace M] {terms : ℕ → M}
    {ε : ℝ} (positive : 0 < ε) (apart : ∀ m n, m ≠ n → ε ≤ dist (terms m) (terms n)) :
    ¬ ∃ x, NetCluster terms x := by
  rintro ⟨point, cluster⟩
  have visits := frequently_atTop.1 ((lemma_7_1_1 terms).1 cluster _
    (Metric.ball_mem_nhds point (half_pos positive)))
  obtain ⟨first, _, left⟩ := visits 0
  obtain ⟨second, later, right⟩ := visits (first + 1)
  rw [Metric.mem_ball] at left right
  linarith [apart first second (by omega), dist_triangle_right (terms first) (terms second) point]
abbrev SeparatedSequenceCannotCluster := @problem_7_1_6

theorem problem_7_1_7 : letI := rayTopology
    T0Space ℝ ∧ AccPt (0 : ℝ) (𝓟 {1}) ∧ ¬ OmegaAccumulation (0 : ℝ) {1} := by
  letI := rayTopology
  refine ⟨example_4_1_2, accPt_iff_nhds.2 ?_,
    fun many => many univ univ_mem (by simp)⟩
  intro U near
  obtain ⟨V, inside, opened, contains⟩ := mem_nhds_iff.1 near
  refine ⟨1, ⟨inside ?_, rfl⟩, one_ne_zero⟩
  rcases (rayOpen V).1 opened with rfl | rfl | ⟨bound, rfl⟩
  · exact (notMem_empty _ contains).elim
  · trivial
  · exact mem_Ioi.mpr (lt_trans (mem_Ioi.mp contains) zero_lt_one)
abbrev RaySingletonAccumulates := problem_7_1_7

theorem problem_7_1_8 [SecondCountableTopology X] (large : ¬ S.Countable) :
    ∃ x, AccPt x (𝓟 S) := by
  by_contra! none
  letI := discreteTopology_of_noAccPts (E := S) (fun point _ => none point)
  exact large (show Countable S from countable_of_Lindelof_of_discrete)
abbrev UncountableSetAccumulates := @problem_7_1_8

theorem problem_7_1_13_b [CompactSpace X] (distinct : Function.Injective sequence)
    (lists : range sequence = S) (unique : ∀ y, AccPt y (𝓟 S) → y = x) :
    Tendsto sequence atTop (𝓝 x) := by
  subst S
  exact tendsto_nhds_of_unique_mapClusterPt fun y cluster =>
    unique y (omega_accumulates (injective_cluster_omega distinct cluster))
abbrev EnumerationOfSingleAccumulationSetConverges := @problem_7_1_13_b

theorem problem_7_1_116_hint [T1Space X] (failure : ¬ CountablyCompactSpace X) :
    ∃ S : Set X, S.Countable ∧ S.Infinite ∧ IsClosed S ∧ DiscreteTopology S := by
  rw [theorem_7_1_2_iv] at failure
  push Not at failure
  obtain ⟨A, infinite, noCluster⟩ := failure
  let enumeration := Set.Infinite.natEmbedding A infinite
  let sample : ℕ → X := Subtype.val ∘ enumeration
  have distinct : Function.Injective sample :=
    Subtype.val_injective.comp enumeration.injective
  have inside : range sample ⊆ A := range_subset_iff.2 fun n => (enumeration n).property
  have none (y : X) (accumulates : AccPt y (𝓟 (range sample))) : False :=
    noCluster y (accumulates.mono (principal_mono.2 inside))
  exact ⟨_, countable_range sample, infinite_range_of_injective distinct,
    isClosed_iff_accPt.2 fun y accumulates => (none y accumulates).elim,
    discreteTopology_of_noAccPts fun y _ => none y⟩
abbrev ClosedDiscreteWitness := @problem_7_1_116_hint

theorem problem_7_1_104_ii [T1Space X] : CountablyCompactSpace X ↔
    ∀ S : Set X, S.Countable → IsClosed S → IsCountablyCompact S := by
  refine ⟨fun _ _ _ closed => closed.isCountablyCompact, ?_⟩
  intro condition
  by_contra failure
  obtain ⟨A, small, infinite, closed, discrete⟩ := problem_7_1_116_hint failure
  letI := infinite.to_subtype
  exact problem_5_4_13 (isCountablyCompact_iff_countablyCompactSpace.1 (condition A small closed))
abbrev CountableCompactnessOnClosedCountableSets := @problem_7_1_104_ii

theorem problem_7_1_104_iii [T1Space X] : CountablyCompactSpace X ↔
    ∀ S : Set X, S.Countable → IsClosed S → IsCompact S := by
  refine ⟨?_, fun condition => problem_7_1_104_ii.2 fun A small closed =>
    (condition A small closed).isCountablyCompact⟩
  intro compact A small closed
  letI : Countable A := small
  letI : CountablyCompactSpace A := isCountablyCompact_iff_countablyCompactSpace.1
    closed.isCountablyCompact
  exact isCompact_iff_compactSpace.2 problem_5_4_2
abbrev CompactnessOnClosedCountableSets := @problem_7_1_104_iii

theorem problem_7_1_114 [CountablyCompactSpace X] : Pseudocompact X := by
  intro value
  have compact : IsCompact (range value) := by
    rw [← example_7_1_3_b, ← image_univ]
    exact CountablyCompactSpace.isCountablyCompact_univ.image value.continuous
  exact ⟨compact.bddAbove, compact.bddBelow⟩
abbrev CountableCompactnessBoundsFunctions := @problem_7_1_114

theorem problem_7_1_115 : letI := ProgressionTopology
    T2Space ℕ+ ∧ Pseudocompact ℕ+ ∧ ¬ CountablyCompactSpace ℕ+ := by
  letI := ProgressionTopology
  obtain ⟨hausdorff, bounded, irregular⟩ := problem_5_3_103
  refine ⟨hausdorff, bounded, fun compact => ?_⟩
  letI : CompactSpace ℕ+ := problem_5_4_2
  exact irregular inferInstance
abbrev PseudocompactHausdorffNotCountablyCompact := problem_7_1_115

theorem problem_7_1_116 : letI := ProgressionTopology
    Pseudocompact ℕ+ ∧ ∃ S : Set ℕ+, IsClosed S ∧ ¬ Pseudocompact S := by
  letI := ProgressionTopology
  obtain ⟨hausdorff, bounded, failure⟩ := problem_7_1_115
  obtain ⟨S, small, infinite, closed, discrete⟩ := problem_7_1_116_hint failure
  letI := infinite.to_subtype
  let enumeration := Infinite.natEmbedding S
  let value : C(S, ℝ) := ⟨fun point => (Function.invFun enumeration point : ℕ),
    continuous_of_discreteTopology⟩
  refine ⟨bounded, S, closed, fun inherited => ?_⟩
  obtain ⟨bound, bounds⟩ := (inherited value).1
  obtain ⟨n, above⟩ := exists_nat_gt bound
  have below := bounds (mem_range_self (f := value) (enumeration n))
  exact above.not_ge (by simpa [value, Function.leftInverse_invFun enumeration.injective _] using below)
abbrev PseudocompactnessNotClosedHereditary := problem_7_1_116

end Wilansky.TopologyForAnalysis.Chapter07
