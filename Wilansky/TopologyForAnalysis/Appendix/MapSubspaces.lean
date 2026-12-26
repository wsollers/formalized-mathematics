import Wilansky.TopologyForAnalysis.Appendix.CompactFactors
import Wilansky.TopologyForAnalysis.Appendix.SequencesAndClosure
import Wilansky.TopologyForAnalysis.Chapter06.Powers
import Mathlib.Topology.Metrizable.ContinuousMap

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace Chapter02 Chapter03 Chapter05 Chapter08

section FunctionSpaces
variable {X M : Type*} [TopologicalSpace X] [CompactSpace X] [MetricSpace M] [CompactSpace M]

theorem p380_l06 {S : Set C(X,M)} (small : IsCountablyCompact S) : IsSeqCompact S :=
  small.isSeqCompact
abbrev CountablyCompactMapFamiliesAreSequentiallyCompact := @p380_l06

theorem p355_l70 {S : Set C(X,M)} (small : IsSeqCompact S) : IsCompact S := small.isCompact
abbrev SequentiallyCompactMapFamiliesAreCompact := @p355_l70

theorem p354_l67 {S : Set C(X,M)} (small : IsCountablyCompact S) : IsCompact S :=
  p355_l70 (p380_l06 small)
abbrev CountablyCompactMapFamiliesAreCompact := @p354_l67
end FunctionSpaces

theorem p380_l58 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T0Space Y] :
    T0Space C(X,Y) := inferInstance
abbrev KolmogorovCompactOpenSpaces := @p380_l58

theorem p364_l08 :
    CompactSpace (ℝ → unitInterval) ∧ SeparableSpace (ℝ → unitInterval) ∧
      ∃ S : Set (ℝ → unitInterval), ¬ SeparableSpace S :=
  ⟨inferInstance,Chapter06.problem_6_7_201_a,Chapter06.spikes,Chapter06.problem_6_7_201_d⟩
abbrev CompactSeparableCubeNotHereditarilySeparable := p364_l08

theorem p364_l19 : ∃ S : Set (ℝ → ℝ), ¬ SeparableSpace S := by
  let includeCube : (ℝ → unitInterval) → (ℝ → ℝ) := fun f i => f i
  have embedding : IsEmbedding includeCube :=
    IsEmbedding.piMap fun _ => IsEmbedding.subtypeVal
  let send : Chapter06.spikes → ℝ → ℝ := includeCube ∘ Subtype.val
  have restricted : IsEmbedding send :=
    embedding.comp (IsEmbedding.subtypeVal (p := (· ∈ Chapter06.spikes)))
  refine ⟨range send,fun small => ?_⟩
  let chart := restricted.toHomeomorph.symm
  exact Chapter06.problem_6_7_201_d (chart.surjective.denseRange.separableSpace chart.continuous)
abbrev RealPowerNotHereditarilySeparable := p364_l19

theorem p387_l60 {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {x : X} (closed : IsSeqClosed ({x}ᶜ : Set X)) :
    IsCountablyCompact ({x}ᶜ : Set X) := by
  apply isCountablyCompact_iff_seq_clusterPt.mpr
  intro terms eventuallyInside
  by_contra! none
  have limit : Tendsto terms atTop (𝓝 x) := by
    apply tendsto_nhds_of_unique_mapClusterPt
    intro y cluster
    by_contra different
    exact none y different cluster
  obtain ⟨start,after⟩ := eventually_atTop.mp eventuallyInside
  have later : Tendsto (fun n : ℕ => n + start) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n start) tendsto_id
  exact closed (fun n => after _ (Nat.le_add_left start n)) (limit.comp later) rfl
abbrev SequentiallyClosedPunctureOfCompactSpaceCountablyCompact := @p387_l60

theorem p387_l41 :
    letI : TopologicalSpace (Option ↥ReciprocalSpace) := DuplicatedPointTopology tip
    T1Space (Option ↥ReciprocalSpace) ∧ ¬ T2Space (Option ↥ReciprocalSpace) ∧
    ¬ ∃ U : Set (Option ↥ReciprocalSpace), IsClopen U ∧ some tip ∈ U ∧ none ∉ U := by
  letI : CompactSpace ↥ReciprocalSpace :=
    isCompact_iff_compactSpace.mp reciprocalLimit.isCompact_insert_range
  letI : TopologicalSpace (Option ↥ReciprocalSpace) := DuplicatedPointTopology tip
  refine ⟨(problem_5_4_115_b tip example_5_2_6.2).1,?_,?_⟩
  · intro separated
    obtain ⟨U,V,left,right,here,there,apart⟩ := t2_separation (Option.some_ne_none tip)
    obtain ⟨_,first,second⟩ := problem_3_2_110_b tip example_5_2_6.2 left right here there
    exact disjoint_left.mp apart first second
  · rintro ⟨U,both,here,there⟩
    obtain ⟨_,first,second⟩ :=
      problem_3_2_110_b tip example_5_2_6.2 both.2 both.1.isOpen_compl here there
    exact second first
abbrev DoubledSequenceLimitHasNoSeparatingClopenNeighborhood := p387_l41

theorem p387_l43 :
    @ZeroDimensional (Option ↥ReciprocalSpace) (DuplicatedPointTopology tip) → False := by
  letI : TopologicalSpace (Option ↥ReciprocalSpace) := DuplicatedPointTopology tip
  haveI := p387_l41.1
  intro basis
  obtain ⟨U,both,here,inside⟩ := clopenLocalTest.mp basis (some tip) {none}ᶜ
    (Option.some_ne_none _) isOpen_compl_singleton
  exact p387_l41.2.2 ⟨U,both,here,fun hit => inside hit rfl⟩
abbrev DoubledSequenceLimitPreventsClopenBasis := p387_l43

end Wilansky.TopologyForAnalysis.Appendix
