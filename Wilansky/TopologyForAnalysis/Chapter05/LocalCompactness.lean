import Wilansky.TopologyForAnalysis.Chapter05.CompactMaps
import Wilansky.TopologyForAnalysis.Chapter04.Retractions
import Wilansky.TopologyForAnalysis.Chapter02.ClosureProblems

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter05
open Set Topology TopologicalSpace Filter Chapter02 Chapter03 Chapter04
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {D : Set X}

theorem p104_l29 : LocallyCompactSpace X ↔ LocalProperty (X := X) IsCompact := by
  constructor
  · intro space x N near
    obtain ⟨K,around,inside,compact⟩ := local_compact_nhds near
    exact ⟨K,around,compact,inside⟩
  · intro property
    constructor
    intro x N near
    obtain ⟨K,around,compact,inside⟩ := property x N near
    exact ⟨K,around,inside,compact⟩
abbrev LocalCompactnessNeighborhoodTest := @p104_l29
theorem theorem_5_4_11_a [CompactSpace X] [RegularSpace X] : LocallyCompactSpace X :=
  p104_l29.mpr fun _ _ near => by
    obtain ⟨F,around,closed,inside⟩ := exists_mem_nhds_isClosed_subset near
    exact ⟨_,around,closed.isCompact,inside⟩
abbrev CompactRegularLocallyCompact := @theorem_5_4_11_a
theorem theorem_5_4_11_b [CompactSpace X] [T2Space X] : LocallyCompactSpace X :=
  theorem_5_4_11_a
abbrev CompactHausdorffLocallyCompact := @theorem_5_4_11_b
theorem theorem_5_4_12 [LocallyCompactSpace X] (opened : IsOpen D) : LocallyCompactSpace D :=
  opened.locallyCompactSpace
abbrev OpenSubspaceLocallyCompact := @theorem_5_4_12
theorem corollary_5_4_1 [CompactSpace X] [RegularSpace X] (opened : IsOpen D) :
    LocallyCompactSpace D :=
  letI := theorem_5_4_11_a (X := X)
  opened.locallyCompactSpace
abbrev OpenPartsOfCompactRegularSpaces := @corollary_5_4_1

theorem problem_5_4_102 [T2Space X] [LocallyCompactSpace D] : IsLocallyClosed D := by
  refine ⟨interior (D ∪ (closure D)ᶜ),closure D,isOpen_interior,isClosed_closure,?_⟩
  apply Subset.antisymm
  · intro x member
    let point : D := ⟨x,member⟩
    obtain ⟨K,around,_,compact⟩ := local_compact_nhds (univ_mem : univ ∈ 𝓝 point)
    obtain ⟨V,near,inside⟩ := (mem_nhds_subtype D point K).mp around
    obtain ⟨U,subset,opened,hit⟩ := mem_nhds_iff.mp near
    refine ⟨mem_interior_iff_mem_nhds.mpr (mem_of_superset (opened.mem_nhds hit) ?_),
      subset_closure member⟩
    intro y inU
    apply or_iff_not_imp_right.mpr
    intro adherent
    have lies : y ∈ Subtype.val '' K := by
      apply (compact.image continuous_subtype_val).isClosed.closure_subset
      apply mem_closure_iff.mpr
      intro W openW contains
      obtain ⟨z,⟨inW,inU'⟩,belongs⟩ := mem_closure_iff.mp (not_not.mp adherent) (W ∩ U)
        (openW.inter opened) ⟨contains,inU⟩
      exact ⟨z,inW,⟨⟨z,belongs⟩,inside (subset inU'),rfl⟩⟩
    exact (image_subset_iff.mpr (fun z _ => z.property)) lies
  · exact fun _ pair => (interior_subset pair.1).resolve_right (fun outside => outside pair.2)
abbrev LocallyCompactSubspaceOpenInClosure := @problem_5_4_102
theorem theorem_5_4_13 [T2Space X] [LocallyCompactSpace D] (dense : Dense D) : IsOpen D := by
  obtain ⟨U,F,opened,closed,equal⟩ := problem_5_4_102 (D := D)
  have whole : F = univ := eq_univ_of_forall fun x =>
    closure_minimal (equal.le.trans inter_subset_right) closed (dense x)
  rw [equal,whole,inter_univ]; exact opened
abbrev DenseLocallyCompactSubspaceOpen := @theorem_5_4_13
theorem p104_l51 : LocallyCompactSpace ℝ ∧
    ¬ LocallyCompactSpace ↥(range ((↑) : ℚ → ℝ)) := by
  refine ⟨inferInstance,fun localCompact => ?_⟩
  have opened := theorem_5_4_13 (D := range ((↑) : ℚ → ℝ)) Rat.denseRange_cast
  obtain ⟨x,⟨q,rfl⟩,irrational⟩ := dense_irrational.inter_open_nonempty _ opened (range_nonempty _)
  exact irrational (mem_range_self q)
abbrev RationalSubspaceNotLocallyCompact := p104_l51

theorem problem_5_4_3 [LocallyCompactSpace X] (closed : IsClosed D) : LocallyCompactSpace D :=
  closed.locallyCompactSpace
abbrev ClosedSubspaceLocallyCompact := @problem_5_4_3
theorem problem_5_4_15 [LocallyCompactSpace X] {f : X → Y} (regular : Continuous f)
    (opened : IsOpenMap f) (onto : Function.Surjective f) : LocallyCompactSpace Y := by
  constructor
  intro y U near
  obtain ⟨x,rfl⟩ := onto y
  obtain ⟨K,around,inside,compact⟩ := local_compact_nhds (regular.continuousAt near)
  exact ⟨_,opened.image_mem_nhds around,image_subset_iff.mpr inside,compact.image regular⟩
abbrev OpenContinuousImageLocallyCompact := @problem_5_4_15
theorem problem_5_4_16 [LocallyCompactSpace X] (retract : Retract D) : LocallyCompactSpace D := by
  obtain ⟨r,regular,fixes⟩ := retract
  constructor
  intro x U near
  have pre : r ⁻¹' U ∈ 𝓝 x.val := regular.continuousAt (by rw [fixes]; exact near)
  obtain ⟨K,around,inside,compact⟩ := local_compact_nhds pre
  refine ⟨r '' K,mem_of_superset (continuous_subtype_val.continuousAt around) ?_,
    image_subset_iff.mpr inside,compact.image regular⟩
  exact fun y member => ⟨_,member,fixes y⟩
abbrev RetractsLocallyCompact := @problem_5_4_16
theorem problem_5_4_101 [LocallyCompactSpace X] [T2Space X] : RegularSpace X := inferInstance
abbrev LocallyCompactHausdorffRegular := @problem_5_4_101
theorem problem_5_4_103 [LocallyCompactSpace X] [T2Space X] {F G : Set X}
    (closed : IsClosed F) (opened : IsOpen G) : LocallyCompactSpace ↥(F ∩ G) :=
  (closed.isLocallyClosed.inter opened.isLocallyClosed).locallyCompactSpace
abbrev LocallyClosedSubspaceLocallyCompact := @problem_5_4_103

theorem closedFamilyRefines {x : X} {K : Set X} (compact : IsCompact K)
    {ι : Type*} {F : ι → Set X} (closed : ∀ i, IsClosed (F i))
    (pin : (⋂ i, F i) ⊆ {x}) {U : Set X} (near : U ∈ 𝓝 x) :
    ∃ J : Finset ι, K ∩ (⋂ i ∈ J, F i) ⊆ U := by
  have avoids : (K ∩ (interior U)ᶜ) ∩ (⋂ i, F i) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro y ⟨⟨_,outside⟩,member⟩
    have equal : y = x := pin member
    exact outside (equal.symm ▸ mem_interior_iff_mem_nhds.mpr near)
  have remaining := compact.inter_right (isOpen_interior (s := U)).isClosed_compl
  obtain ⟨J,empty⟩ := remaining.elim_finite_subfamily_closed F closed avoids
  refine ⟨J,fun y member => ?_⟩
  by_contra outside
  exact (eq_empty_iff_forall_notMem.mp empty y)
    ⟨⟨member.1,fun inside => outside (interior_subset inside)⟩,member.2⟩

theorem problem_5_4_201 [RegularSpace X] {x : X} (pin : IsGδ ({x} : Set X))
    {K : Set X} (near : K ∈ 𝓝 x) (compact : IsCompact K) : FirstCountableAt x := by
  obtain ⟨U,opened,equal⟩ := isGδ_iff_eq_iInter_nat.mp pin
  have all : x ∈ ⋂ n, U n := by rw [← equal]; exact rfl
  choose F around closed smaller using fun n => exists_mem_nhds_isClosed_subset
    ((opened n).mem_nhds (mem_iInter.mp all n))
  have fixed : (⋂ n, F n) ⊆ {x} := (iInter_mono smaller).trans equal.ge
  let N := fun J : Finset ℕ => K ∩ ⋂ n ∈ J, F n
  apply (p047_l27 x).mpr
  refine ⟨_,countable_range N,?_,?_⟩
  · rintro _ ⟨J,rfl⟩
    exact inter_mem near ((biInter_finset_mem J).mpr fun n _ => around n)
  · intro V neighborhood
    obtain ⟨J,inside⟩ := closedFamilyRefines compact closed fixed neighborhood
    exact ⟨_,mem_range_self J,inside⟩
abbrev CompactNeighborhoodSingletonGDeltaFirstCountable := @problem_5_4_201
theorem problem_5_4_202 [Countable X] [T3Space X] [LocallyCompactSpace X] :
    SecondCountableTopology X := by
  letI : HereditarilyLindelofSpace X := ⟨fun S _ => S.to_countable.isLindelof⟩
  haveI : FirstCountableTopology X := by
    constructor
    intro x
    obtain ⟨K,near,_,compact⟩ := local_compact_nhds (univ_mem : univ ∈ 𝓝 x)
    exact problem_5_4_201 (problem_5_3_107.2 _ isClosed_singleton) near compact
  exact example_5_3_4_c
abbrev CountableLocallyCompactRegularHausdorffSecondCountable := @problem_5_4_202

theorem problem_5_4_205_hint {a b : ℝ} (above : a < b) :
    @IsClosed ℝ RightHalfOpenTopology (Ico a b) ∧ ¬ @IsCompact ℝ RightHalfOpenTopology (Ico a b) := by
  refine ⟨(p044_l09 a b).1,fun compact => above.not_ge (isCompact_Ico_iff.mp ?_)⟩
  simpa only [Set.image_id] using
    @IsCompact.image ℝ ℝ RightHalfOpenTopology inferInstance (Ico a b) id compact
      (continuous_id_of_le p044_l13.le)
abbrev HalfOpenIntervalsClosedButNotCompact := @problem_5_4_205_hint
theorem problem_5_4_205_b {K : Set ℝ} (compact : @IsCompact ℝ RightHalfOpenTopology K) :
    @interior ℝ RightHalfOpenTopology K = ∅ := by
  letI : TopologicalSpace ℝ := RightHalfOpenTopology
  apply eq_empty_iff_forall_notMem.mpr
  intro x member
  obtain ⟨b,above,inside⟩ := (rightNeighborhood _ _).mp (mem_interior_iff_mem_nhds.mp member)
  exact (problem_5_4_205_hint above).2
    (compact.of_isClosed_subset (p044_l09 x b).1 inside)
abbrev RightHalfOpenCompactSetsHaveEmptyInterior := @problem_5_4_205_b
theorem problem_5_4_205_a : ¬ @LocallyCompactSpace ℝ RightHalfOpenTopology := by
  letI : TopologicalSpace ℝ := RightHalfOpenTopology
  intro locallyCompact
  obtain ⟨K,near,_,compact⟩ := local_compact_nhds (univ_mem : univ ∈ 𝓝 (0:ℝ))
  exact (eq_empty_iff_forall_notMem.mp (problem_5_4_205_b compact) 0)
    (mem_interior_iff_mem_nhds.mpr near)
abbrev RightHalfOpenNotLocallyCompact := problem_5_4_205_a

theorem problem_5_4_207_a [CompactSpace X]
    (pin : ∀ x : X, (⋂ U : {U : Set X // IsClopen U ∧ x ∈ U}, U.val) = {x}) :
    ZeroDimensional X := by
  apply clopenLocalTest.mpr
  intro x U member opened
  let B := {V : Set X // IsClopen V ∧ x ∈ V}
  obtain ⟨J,small⟩ := closedFamilyRefines isCompact_univ (fun V : B => V.property.1.1)
    (pin x).le (opened.mem_nhds member)
  refine ⟨⋂ V ∈ J, V.val,⟨isClosed_biInter fun V _ => V.property.1.1,
    J.finite_toSet.isOpen_biInter fun V _ => V.property.1.2⟩,
    mem_iInter₂.mpr fun V _ => V.property.2,fun _ inside => small ⟨trivial,inside⟩⟩
abbrev CompactClopenPointTest := @problem_5_4_207_a
theorem problem_5_4_207_b [CompactSpace X]
    (pin : ∀ x : X, (⋂ U : {U : Set X // IsClopen U ∧ x ∈ U}, U.val) = {x}) :
    T35Space X := by
  refine p081_l13.mpr ⟨problem_4_3_103 (problem_5_4_207_a pin),⟨fun x => ?_⟩⟩
  rw [← pin x]
  exact isClosed_iInter fun U => U.property.1.1
abbrev CompactClopenPointTestTychonoff := @problem_5_4_207_b

end Wilansky.TopologyForAnalysis.Chapter05
