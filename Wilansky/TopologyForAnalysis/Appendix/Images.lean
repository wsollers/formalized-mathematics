import Wilansky.TopologyForAnalysis.Chapter05.CompactMaps
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Compactness.CountablyCompact

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

theorem p355_l13 (proper : IsProperMap f) {K : Set Y} (compact : IsCompact K) :
    IsCompact (f ⁻¹' K) := proper.isCompact_preimage compact
abbrev PerfectPreimageCompact := @p355_l13

theorem p359_l21 (proper : IsProperMap f) {K : Set Y} (small : IsCountablyCompact K) :
    IsCountablyCompact (f ⁻¹' K) := by
  intro family nonempty countable supported
  have projected : map f family ≤ 𝓟 K := by
    rw [map_le_iff_le_comap,comap_principal]
    exact supported
  obtain ⟨y,member,adherent⟩ := small projected
  obtain ⟨x,rfl,cluster⟩ := proper.clusterPt_of_mapClusterPt adherent
  exact ⟨x,member,cluster⟩
abbrev PerfectPreimagesCountablyCompact := @p359_l21

theorem p359_l30 [CompactSpace X] [CountablyCompactSpace Y] :
    CountablyCompactSpace (X × Y) :=
  isCountablyCompact_univ_iff.mp
    (p359_l21 isProperMap_snd_of_compactSpace CountablyCompactSpace.isCountablyCompact_univ)
abbrev CompactTimesCountablyCompact := @p359_l30

theorem p366_l71 (proper : IsProperMap f) {K : Set Y} (small : IsLindelof K) :
    IsLindelof (f ⁻¹' K) := by
  intro family nonempty countableIntersections supported
  have projected : map f family ≤ 𝓟 K := by
    rw [map_le_iff_le_comap,comap_principal]
    exact supported
  obtain ⟨y,member,adherent⟩ := small projected
  obtain ⟨x,rfl,cluster⟩ := proper.clusterPt_of_mapClusterPt adherent
  exact ⟨x,member,cluster⟩
abbrev PerfectPreimagesLindelof := @p366_l71

theorem p366_l41 [LindelofSpace X] [CompactSpace Y] : LindelofSpace (X × Y) :=
  isLindelof_univ_iff.mp (p366_l71 isProperMap_fst_of_compactSpace isLindelof_univ)
abbrev LindelofTimesCompact := @p366_l41

private theorem pushSeparation (closed : IsClosedMap f) (onto : Function.Surjective f)
    {A B : Set Y} (apart : SeparatedNhds (f ⁻¹' A) (f ⁻¹' B)) : SeparatedNhds A B := by
  obtain ⟨U,V,openU,openV,left,right,separate⟩ := apart
  refine ⟨(f '' Uᶜ)ᶜ,(f '' Vᶜ)ᶜ,(closed _ openU.isClosed_compl).isOpen_compl,
    (closed _ openV.isClosed_compl).isOpen_compl,?_,?_,disjoint_left.mpr ?_⟩
  · rintro _ member ⟨x,outside,rfl⟩
    exact outside (left member)
  · rintro _ member ⟨x,outside,rfl⟩
    exact outside (right member)
  · intro y first second
    obtain ⟨x,rfl⟩ := onto y
    have inU : x ∈ U := by
      by_contra outside
      exact first ⟨x,outside,rfl⟩
    exact second ⟨x,disjoint_left.mp separate inU,rfl⟩

private theorem closedImagePoints [T1Space X] (closed : IsClosedMap f)
    (onto : Function.Surjective f) : T1Space Y := by
  constructor
  intro y
  obtain ⟨x,rfl⟩ := onto y
  simpa using closed {x} isClosed_singleton

theorem p370_l12 [NormalSpace X] (regular : Continuous f) (closed : IsClosedMap f)
    (onto : Function.Surjective f) : NormalSpace Y := by
  constructor
  intro A B first second disjoint
  exact pushSeparation closed onto (normal_separation (first.preimage regular)
    (second.preimage regular) (disjoint.preimage f))
abbrev NormalityDescendsAlongClosedSurjections := @p370_l12

theorem p383_l07 [T4Space X] (regular : Continuous f) (closed : IsClosedMap f)
    (onto : Function.Surjective f) : T4Space Y := by
  letI := closedImagePoints closed onto
  letI := p370_l12 regular closed onto
  infer_instance
abbrev ClosedSurjectiveImagesTFour := @p383_l07

theorem p381_l35 [T2Space X] (proper : IsProperMap f) (onto : Function.Surjective f) :
    T2Space Y := by
  constructor
  intro x y different
  have apart : Disjoint ({x} : Set Y) {y} := disjoint_singleton.mpr different
  obtain ⟨U,V,left,right,first,second,disjoint⟩ := pushSeparation proper.isClosedMap onto
    (A := {x}) (B := {y}) (SeparatedNhds.of_isCompact_isCompact
      (proper.isCompact_preimage isCompact_singleton)
      (proper.isCompact_preimage isCompact_singleton) (apart.preimage f))
  exact ⟨U,V,left,right,first rfl,second rfl,disjoint⟩
abbrev PerfectImagesHausdorff := @p381_l35

theorem p375_l08 [RegularSpace X] (proper : IsProperMap f) (onto : Function.Surjective f) :
    RegularSpace Y := by
  apply RegularSpace.of_exists_mem_nhds_isClosed_subset
  intro y N near
  obtain ⟨U,small,opened,member⟩ := mem_nhds_iff.mp near
  have compact : IsCompact (f ⁻¹' {y}) := proper.isCompact_preimage isCompact_singleton
  obtain ⟨V,openV,contains,bound⟩ := compact.exists_isOpen_closure_subset
    ((opened.preimage proper.continuous).mem_nhdsSet.mpr (preimage_mono (singleton_subset_iff.mpr member)))
  refine ⟨f '' closure V,?_,proper.isClosedMap _ isClosed_closure,?_⟩
  · have hit : y ∈ (f '' Vᶜ)ᶜ := by
      rintro ⟨x,outside,rfl⟩
      exact outside (contains rfl)
    apply Filter.mem_of_superset
      ((proper.isClosedMap _ openV.isClosed_compl).isOpen_compl.mem_nhds hit)
    intro z inside
    obtain ⟨x,rfl⟩ := onto z
    exact ⟨x,subset_closure (by by_contra outside; exact inside ⟨x,outside,rfl⟩),rfl⟩
  · rintro _ ⟨x,inside,rfl⟩
    exact small (bound inside)
abbrev PerfectImagesRegular := @p375_l08

theorem p382_l07 [T3Space X] (proper : IsProperMap f) (onto : Function.Surjective f) :
    T3Space Y := by
  haveI := p381_l35 proper onto
  haveI := p375_l08 proper onto
  infer_instance
abbrev PerfectImagesTThree := @p382_l07

theorem p383_l09 [T4Space X] (proper : IsProperMap f) (onto : Function.Surjective f) :
    T4Space Y := p383_l07 proper.continuous proper.isClosedMap onto
abbrev PerfectImagesTFour := @p383_l09

theorem p382_l73 [T4Space X] (regular : Continuous f) (closed : IsClosedMap f)
    (_opened : IsOpenMap f) (onto : Function.Surjective f) : T35Space Y := by
  haveI := p383_l07 regular closed onto
  infer_instance
abbrev OpenAndClosedImagesOfTFourAreTychonoff := @p382_l73

end Wilansky.TopologyForAnalysis.Appendix
