import Wilansky.TopologyForAnalysis.Appendix.CompactFactors
import Wilansky.TopologyForAnalysis.Appendix.SequencesAndClosure
import Wilansky.TopologyForAnalysis.Chapter06.Powers
import Wilansky.TopologyForAnalysis.Chapter08.Saturation
import Wilansky.TopologyForAnalysis.Chapter14.Remainder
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

open Chapter14 in
theorem p387_l55 (z : naturalBoundary) [NormalSpace ↥({z.val}ᶜ : Set (Beta ℕ))] :
    EquivalentOver (Subtype.val : ↥({z}ᶜ : Set naturalBoundary) → naturalBoundary) eta := by
  let P := ({z.val}ᶜ : Set (Beta ℕ))
  let Z := ({z}ᶜ : Set naturalBoundary)
  have closed : IsClosed naturalBoundary := problem_14_1_203_b.2.1
  haveI : CompactSpace naturalBoundary := isCompact_iff_compactSpace.mp closed.isCompact
  have dense : Dense Z := by
    intro y
    unfold Z
    rw [closure_compl]
    intro hit
    have equal : y = z := mem_singleton_iff.mp (interior_subset hit)
    rw [equal] at hit
    have whole : interior ({z} : Set naturalBoundary) = {z} :=
      Subset.antisymm interior_subset (singleton_subset_iff.mpr hit)
    exact ((problem_8_3_202_criterion _).mp problem_8_3_202_nat).2 z
      (interior_eq_iff_isOpen.mp whole)
  refine theorem_8_5_2 ⟨p172_l05 dense,inferInstance⟩ ?_
  let j : Z → P := fun w => ⟨w.val.val,fun same => w.property (Subtype.ext same)⟩
  have embedding : IsEmbedding j := by
    have intoBoundary : IsEmbedding (Subtype.val : Z → naturalBoundary) := IsEmbedding.subtypeVal
    have intoBeta : IsEmbedding (Subtype.val : naturalBoundary → Beta ℕ) := IsEmbedding.subtypeVal
    exact (intoBeta.comp intoBoundary).codRestrict P (fun w => (j w).property)
  have image : range j = (Subtype.val : P → Beta ℕ) ⁻¹' naturalBoundary := by
    ext y
    constructor
    · rintro ⟨w,rfl⟩
      exact w.val.property
    · intro member
      exact ⟨⟨⟨y.val,member⟩,fun same => y.property (congrArg Subtype.val same)⟩,Subtype.ext rfl⟩
  have closedMap : IsClosedEmbedding j :=
    ⟨embedding,by rw [image]; exact closed.preimage continuous_subtype_val⟩
  have extendsReal : CEmbedded j := fun f => f.exists_extension' closedMap
  have originals : range (eta (X := ℕ)) ⊆ P := by
    intro y inside same
    change y = z.val at same
    rw [same] at inside
    exact z.property inside
  -- The extension on the punctured space must still be bounded for
  -- Example 8.5.3 to carry it over the deleted point.
  intro f bounds
  obtain ⟨g,bounded,first⟩ := problem_8_5_3 (example_8_5_2_a extendsReal) f bounds
  obtain ⟨F,second⟩ := (example_8_5_3 originals).2.1 g bounded
  exact ⟨⟨F ∘ Subtype.val,F.continuous.comp continuous_subtype_val⟩,
    funext fun w => (congrFun second (j w)).trans (congrFun first w)⟩
abbrev PuncturedRemainderBetaUnderNormality := p387_l55

theorem p387_l59 {X : Type*} [TopologicalSpace X] [T35Space X] [SigmaCompactSpace X]
    [TotallyDisconnectedSpace (Beta X)] {z : Beta X} (outside : z ∉ range eta) :
    IsSeqClosed ({z}ᶜ : Set (Beta X)) := by
  intro u y inside limit
  change y ≠ z
  intro equal
  subst y
  -- Adjoin just the terms. This intermediate space is still sigma compact
  -- and has the same Stone–Čech compactification, even for terms in the remainder.
  let points : X ⊕ ℕ → Beta X := Sum.elim eta u
  let D := range points
  have contains : range eta ⊆ D := by
    rintro _ ⟨a,rfl⟩
    exact ⟨Sum.inl a,rfl⟩
  have missing : z ∉ D := by
    rintro ⟨a | n,equal⟩
    · exact outside ⟨a,equal⟩
    exact inside n equal
  have regular : Continuous points := etaContinuous.sumElim continuous_of_discreteTopology
  haveI : SigmaCompactSpace D := isSigmaCompact_iff_sigmaCompactSpace.mp (isSigmaCompact_range regular)
  haveI : NormalSpace D := theorem_5_3_5.1
  obtain ⟨h,agrees⟩ := (example_8_5_3 contains).2.2
  have remainder : h z ∉ range eta := by
    rintro ⟨a,equal⟩
    have same : a.val = z := h.injective ((congrFun agrees a).trans equal)
    exact missing (same ▸ a.property)
  let terms : ℕ → D := fun n => ⟨u n,Sum.inr n,rfl⟩
  apply theorem_8_3_2_b remainder terms
  exact ((h.continuous.tendsto z).comp limit).congr' (.of_forall fun n => congrFun agrees (terms n))
abbrev RemainderPunctureSequentiallyClosed := @p387_l59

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

theorem p359_l63 {X : Type*} [TopologicalSpace X] [T35Space X] [SigmaCompactSpace X]
    [TotallyDisconnectedSpace (Beta X)] {z : Beta X} (outside : z ∉ range eta) :
    IsCountablyCompact ({z}ᶜ : Set (Beta X)) :=
  p387_l60 (p387_l59 outside)
abbrev CountablyCompactPuncturedStoneCech := @p359_l63

theorem p359_l116 {z : Beta RationalCopy} (outside : z ∉ range eta) :
    IsCountablyCompact ({z}ᶜ : Set (Beta RationalCopy)) := by
  haveI : Countable RationalCopy := (countable_range ((↑) : ℚ → ℝ)).to_subtype
  haveI := problem_8_1_112_c.1
  haveI : TotallyDisconnectedSpace (Beta RationalCopy) := problem_8_3_109_total
  exact p359_l63 outside
abbrev CountablyCompactPuncturedBetaRationals := @p359_l116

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
