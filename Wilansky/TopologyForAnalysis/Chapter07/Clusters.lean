import Wilansky.TopologyForAnalysis.Chapter04.Separation
import Wilansky.TopologyForAnalysis.Chapter05.CompactMaps
import Wilansky.TopologyForAnalysis.Chapter03.Density

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter07
open Set Filter Topology TopologicalSpace Chapter03 Chapter04
universe u
variable {X : Type u} [TopologicalSpace X] {S : Set X} {x : X}

theorem p141_l16 (finite : S.Finite) : IsCompact S := finite.isCompact
abbrev FiniteSetsCompact := @p141_l16

theorem p141_l20 (finite : S.Finite) (value : X → ℝ) :
    BddAbove (value '' S) ∧ BddBelow (value '' S) :=
  ⟨(finite.image value).bddAbove, (finite.image value).bddBelow⟩
abbrev FiniteImageBounds := @p141_l20

theorem p141_l21 (compact : IsCompact S) {value : X → ℝ} (regular : ContinuousOn value S) :
    BddAbove (value '' S) ∧ BddBelow (value '' S) := Chapter05.p103_l21 compact regular
abbrev CompactImageBounds := @p141_l21

theorem p141_l24 : AccPt x (𝓟 S) ↔ ∀ U ∈ 𝓝 x, ∃ y ∈ U ∩ S, y ≠ x :=
  accPt_iff_nhds
abbrev DeletedNeighborhoodTest := @p141_l24

def p141_l27 (x : X) (S : Set X) := ∀ U ∈ 𝓝 x, (U ∩ S).Infinite
abbrev OmegaAccumulation := @p141_l27

theorem omega_accumulates (many : OmegaAccumulation x S) : AccPt x (𝓟 S) := by
  apply accPt_iff_nhds.2
  intro U near
  by_contra missing
  apply many U near
  exact (finite_singleton x).subset fun y inside =>
    Classical.byContradiction fun different => missing ⟨y, inside, different⟩

theorem p141_l29 (finite : S.Finite) (points : S.Nonempty)
    (outside : x ∉ S) : letI : TopologicalSpace X := ⊤
      AccPt x (𝓟 S) ∧ ¬ OmegaAccumulation x S := by
  letI : TopologicalSpace X := ⊤
  refine ⟨accPt_iff_nhds.2 ?_, fun many => many univ univ_mem (finite.inter_of_right _)⟩
  intro U near
  obtain ⟨y, member⟩ := points
  obtain ⟨V, inside, opened, contains⟩ := mem_nhds_iff.1 near
  rcases (TopologicalSpace.isOpen_top_iff _).1 opened with rfl | rfl
  · exact (notMem_empty _ contains).elim
  · exact ⟨y, ⟨inside trivial, member⟩, fun same => outside (same ▸ member)⟩
abbrev IndiscreteFiniteAccumulation := @p141_l29

theorem theorem_7_1_1 [T1Space X] : AccPt x (𝓟 S) ↔ OmegaAccumulation x S :=
  ⟨fun accumulates _ near => Set.Infinite.of_accPt (accumulates.nhds_inter near),
    omega_accumulates⟩
abbrev ClosedPointsUpgradeAccumulation := @theorem_7_1_1

def p142_l22 (x : X) (family : Set (Set X)) := ∀ A ∈ family, x ∈ closure A
abbrev BaseCluster := @p142_l22

theorem example_7_1_1_a (point : ℝ) : ¬ BaseCluster point (range (@Ioi ℝ _)) := by
  intro clusters
  have above := clusters _ (mem_range_self (point + 1))
  rw [closure_Ioi, mem_Ici] at above
  linarith
abbrev UpperTailsEscape := example_7_1_1_a

theorem example_7_1_1_b (point : ℝ) :
    ClusterPt point (𝓝ˢ ({0, 1} : Set ℝ)) ↔ point ∈ ({0, 1} : Set ℝ) := by
  constructor
  · intro cluster
    by_contra outside
    obtain ⟨U, V, openU, openV, contains, includes, apart⟩ :=
      normal_separation (isClosed_singleton (x := point))
        (show IsClosed ({0, 1} : Set ℝ) by simp)
        (by simpa using outside)
    exact (clusterPt_iff_nonempty.1 cluster (openU.mem_nhds (contains rfl))
      (openV.mem_nhdsSet.mpr includes)).not_disjoint apart
  · exact fun member => ClusterPt.of_nhds_le (nhds_le_nhdsSet member)
abbrev PairNeighborhoodClusters := example_7_1_1_b

theorem p142_l27 {U : Set ℝ} (near : U ∈ 𝓝ˢ ({0, 1} : Set ℝ)) :
    (0 : ℝ) ∈ U ∧ 1 ∈ U := by
  have contains := subset_of_mem_nhdsSet near
  exact ⟨contains (by simp),contains (by simp)⟩
abbrev PairRetainedInEveryMember := @p142_l27

theorem example_7_1_1_c (point : ℝ) :
    BaseCluster point (Ioo 0 '' Ioi (0 : ℝ)) ↔ point = 0 := by
  constructor
  · intro cluster
    have bounds (a : ℝ) (positive : 0 < a) : 0 ≤ point ∧ point ≤ a := by
      simpa [closure_Ioo positive.ne] using cluster _ ⟨a, positive, rfl⟩
    refine le_antisymm (le_of_not_gt fun positive => ?_) (bounds 1 one_pos).1
    exact (half_lt_self positive).not_ge (bounds _ (half_pos positive)).2
  · rintro rfl _ ⟨a, positive, rfl⟩
    rw [closure_Ioo (show (0 : ℝ) < a from positive).ne]
    exact ⟨le_rfl, le_of_lt positive⟩
abbrev PuncturedRightIntervalsCluster := example_7_1_1_c

theorem problem_7_1_1 {family : Set (Set X)} (base : IsFilterBase family) :
    ClusterPt x (BaseFilter base) ↔ BaseCluster x family := by
  rw [clusterPt_iff_forall_mem_closure]
  constructor
  · exact fun cluster A member => cluster A ⟨A, member, Subset.rfl⟩
  · rintro cluster _ ⟨A, member, inside⟩
    exact closure_mono inside (cluster A member)
abbrev GeneratorClusterCriterion := @problem_7_1_1

theorem problem_7_1_1_some (F : Filter X) [F.NeBot] :
    ClusterPt x F ↔ ∃ family, ∃ base : IsFilterBase family,
      BaseFilter base = F ∧ BaseCluster x family := by
  constructor
  · exact fun cluster => ⟨F.sets, p052_l50 F, originalBase F,
      clusterPt_iff_forall_mem_closure.1 cluster⟩
  · rintro ⟨family, base, rfl, cluster⟩
    exact (problem_7_1_1 base).2 cluster
abbrev SomeGeneratorSuffices := @problem_7_1_1_some

theorem example_7_1_2 {family : Set (Set X)} (base : IsFilterBase family)
    (limit : BaseLimit base x) : BaseCluster x family :=
  (problem_7_1_1 base).1 (ClusterPt.of_le_nhds' limit (baseProper base))
abbrev FilterBaseLimitClusters := @example_7_1_2

variable {D : Type*} [Preorder D] [IsDirectedOrder D] [Nonempty D]

abbrev p142_l43 (net : D → X) (x : X) := MapClusterPt x atTop net
abbrev NetCluster := @p142_l43

theorem lemma_7_1_1 (net : D → X) :
    NetCluster net x ↔ ∀ U ∈ 𝓝 x, ∃ᶠ index in atTop, net index ∈ U :=
  mapClusterPt_iff_frequently
abbrev FrequentNeighborhoodCriterion := @lemma_7_1_1

theorem problem_7_1_2 (net : D → X) (visits : ∀ U ∈ 𝓝 x, ∃ᶠ i in atTop, net i ∈ U) :
    NetCluster net x := (lemma_7_1_1 net).2 visits
abbrev FrequentVisitsGiveCluster := @problem_7_1_2

theorem problem_7_1_2_subsequence {sequence : ℕ → X} {indices : ℕ → ℕ}
    (increasing : StrictMono indices) (limit : Tendsto (sequence ∘ indices) atTop (𝓝 x)) :
    NetCluster sequence x := limit.mapClusterPt.of_comp increasing.tendsto_atTop
abbrev SubsequenceLimitClusters := @problem_7_1_2_subsequence

theorem problem_7_1_3 (F : Filter X) [F.NeBot] {selection : F.setsᵒᵈ → X}
    (associated : Associated (p052_l50 F) selection)
    (cluster : MapClusterPt x atTop selection) : ClusterPt x F :=
  cluster.clusterPt.mono ((associatedLe _ associated).trans (originalBase F).le)
abbrev SelectionClusterTransfers := @problem_7_1_3

theorem problem_7_1_105_a (F : Filter X) [F.NeBot] :
    ClusterPt x F ↔ MapClusterPt x atTop (CanonicalNet (B := F.sets)) := by
  rw [mapClusterPt_def, canonicalMap]
abbrev CanonicalNetClustersExactly := @problem_7_1_105_a

theorem theorem_7_1_4_filter :
    CompactSpace X ↔ ∀ F : Filter X, F.NeBot → ∃ x, ClusterPt x F := by
  constructor
  · exact fun compact F proper => exists_clusterPt_of_compactSpace F
  · intro clusters
    refine isCompact_univ_iff.1 ?_
    intro F proper _
    obtain ⟨point, cluster⟩ := clusters F proper
    exact ⟨point, trivial, cluster⟩
abbrev CompactByFilters := @theorem_7_1_4_filter

theorem theorem_7_1_4_net :
    CompactSpace X ↔ ∀ (I : Type u) [Preorder I] [IsDirectedOrder I] [Nonempty I]
      (net : I → X), ∃ x, NetCluster net x := by
  rw [theorem_7_1_4_filter]
  constructor
  · exact fun clusters _ _ _ _ net => clusters (map net atTop) inferInstance
  · intro clusters F proper
    obtain ⟨inhabited, directed⟩ := example_3_4_6_a (p052_l50 F)
    obtain ⟨point, cluster⟩ := clusters (CanonicalIndex F.sets) CanonicalNet
    exact ⟨point, (problem_7_1_105_a F).2 cluster⟩
abbrev CompactByNets := @theorem_7_1_4_net

end Wilansky.TopologyForAnalysis.Chapter07
