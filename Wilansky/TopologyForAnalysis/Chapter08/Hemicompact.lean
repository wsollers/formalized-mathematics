import Wilansky.TopologyForAnalysis.Chapter08.CountableUnions
import Wilansky.TopologyForAnalysis.Chapter03.Filters

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Topology Filter OnePoint Chapter02 Chapter03 Chapter05
variable {X : Type*}

def problem_8_1_110_def (family large : Set (Set X)) :=
  large ⊆ family ∧ ∀ S ∈ family, ∃ K ∈ large, S ⊆ K
abbrev Cobase := @problem_8_1_110_def

theorem problem_8_1_110 [TopologicalSpace X] : Cobase univ {S : Set X | IsClosed S} :=
  ⟨subset_univ _,fun S _ => ⟨univ,isClosed_univ,subset_univ _⟩⟩
abbrev ClosedSetsCofinalAmongSubsets := @problem_8_1_110

theorem problem_8_1_111 {B : Set (Set X)} (base : IsFilterBase B) (F : Filter X) :
    BaseFilter base = F ↔ Cobase {S | Sᶜ ∈ F} ((fun U => Uᶜ) '' B) := by
  constructor
  · rintro rfl
    constructor
    · rintro _ ⟨U,member,rfl⟩
      exact ⟨U,member,(compl_compl U).ge⟩
    · rintro S ⟨U,member,inside⟩
      exact ⟨Uᶜ,⟨U,member,rfl⟩,(compl_compl S).ge.trans (compl_subset_compl.mpr inside)⟩
  · rintro ⟨included,dominates⟩
    ext N
    constructor
    · rintro ⟨U,member,inside⟩
      have belongs : Uᶜᶜ ∈ F := included ⟨U,member,rfl⟩
      exact mem_of_superset (by simpa using belongs) inside
    · intro near
      obtain ⟨_,⟨U,member,rfl⟩,inside⟩ := dominates Nᶜ (show Nᶜᶜ ∈ F by simpa)
      exact ⟨U,member,compl_subset_compl.mp inside⟩
abbrev ComplementCobaseGeneratesFilter := @problem_8_1_111

variable [TopologicalSpace X]

def problem_8_1_112_def (X : Type*) [TopologicalSpace X] :=
  ∃ family : Set (Set X), family.Countable ∧ Cobase {K | IsClosed K ∧ IsCompact K} family
abbrev Hemicompact := problem_8_1_112_def

theorem problem_8_1_112_a [T1Space X] (hemi : Hemicompact X) : SigmaCompactSpace X := by
  obtain ⟨family,countable,valid,dominates⟩ := hemi
  refine SigmaCompactSpace.of_countable family countable (fun K member => (valid member).2)
    (eq_univ_of_forall fun x => ?_)
  obtain ⟨K,member,inside⟩ := dominates {x} ⟨isClosed_singleton,isCompact_singleton⟩
  exact mem_sUnion.mpr ⟨K,member,inside rfl⟩
abbrev HemicompactTOneIsSigmaCompact := @problem_8_1_112_a

abbrev outside (K : Set X) := (((↑) : X → OnePoint X) '' K)ᶜ

theorem problem_8_1_113_a : Hemicompact X ↔ FirstCountableAt (∞ : OnePoint X) := by
  rw [p047_l27]
  constructor
  · rintro ⟨family,countable,valid,dominates⟩
    refine ⟨_,countable.image outside,?_,?_⟩
    · rintro _ ⟨K,member,rfl⟩
      exact (isOpen_compl_image_coe.mpr (valid member)).mem_nhds infty_notMem_image_coe
    · intro N near
      obtain ⟨K,good,bound⟩ := hasBasis_nhds_infty.mem_iff.mp near
      obtain ⟨L,member,larger⟩ := dominates K good
      rw [← compl_image_coe] at bound
      exact ⟨_,⟨L,member,rfl⟩,(compl_subset_compl.mpr (image_mono larger)).trans bound⟩
  · rintro ⟨base,small,near,refineBase⟩
    haveI := small.to_subtype
    choose K good bound using fun U : base =>
      hasBasis_nhds_infty.mem_iff.mp (near U.val U.property)
    refine ⟨_,countable_range K,?_,?_⟩
    · rintro _ ⟨U,rfl⟩; exact good U
    · intro L valid
      obtain ⟨U,member,inside⟩ := refineBase _ ((isOpen_compl_image_coe.mpr valid).mem_nhds
        infty_notMem_image_coe)
      let index : base := ⟨U,member⟩
      refine ⟨_,mem_range_self index,fun x hit => ?_⟩
      by_contra absent
      exact inside (bound index (.inl (mem_image_of_mem _ absent))) (mem_image_of_mem _ hit)
abbrev HemicompactIffFirstCountableAtInfinity := @problem_8_1_113_a

theorem problem_8_1_113_b :
    SigmaProperty (fun K : Set X => IsClosed K ∧ IsCompact K) univ ↔
      IsGδ ({∞} : Set (OnePoint X)) := by
  constructor
  · rintro ⟨family,countable,valid,covers⟩
    have equality : ({∞} : Set (OnePoint X)) = ⋂ K ∈ family, outside K := by
      ext point
      induction point using OnePoint.rec with
      | infty => exact iff_of_true rfl (mem_iInter₂.mpr fun _ _ => infty_notMem_image_coe)
      | coe x =>
        obtain ⟨K,member,hit⟩ := mem_sUnion.mp (show x ∈ ⋃₀ family by rw [covers]; trivial)
        exact iff_of_false (coe_ne_infty x) fun all =>
          mem_iInter₂.mp all K member (mem_image_of_mem _ hit)
    rw [equality]
    exact IsGδ.biInter_of_isOpen countable fun K member =>
      isOpen_compl_image_coe.mpr (valid K member)
  · intro pin
    obtain ⟨U,opened,meet⟩ := isGδ_iff_eq_iInter_nat.mp pin
    let K := fun n => (((↑) : X → OnePoint X) ⁻¹' U n)ᶜ
    refine ⟨_,countable_range K,?_,eq_univ_of_forall fun x => ?_⟩
    · rintro _ ⟨n,rfl⟩
      exact ⟨((opened n).preimage continuous_coe).isClosed_compl,
        (OnePoint.isOpen_def.mp (opened n)).1 (mem_iInter.mp (meet ▸ (rfl : ∞ ∈ ({∞} :
          Set (OnePoint X)))) n)⟩
    · by_contra absent
      apply coe_ne_infty x
      change (x : OnePoint X) ∈ ({∞} : Set (OnePoint X))
      rw [meet]
      exact mem_iInter.mpr fun n => Classical.byContradiction fun missing =>
        absent (mem_sUnion.mpr ⟨_,mem_range_self n,missing⟩)
abbrev SigmaClosedCompactIffInfinityGDelta := @problem_8_1_113_b

theorem problem_8_1_113_c [R1Space X] :
    SigmaCompactSpace X ↔ IsGδ ({∞} : Set (OnePoint X)) := by
  rw [← problem_8_1_113_b]
  constructor
  · intro sigma
    refine ⟨_,countable_range (fun n => closure (compactCovering X n)),?_,?_⟩
    · rintro _ ⟨n,rfl⟩
      exact ⟨isClosed_closure,(isCompact_compactCovering X n).closure⟩
    · rw [sUnion_range,iUnion_closure_compactCovering]
  · rintro ⟨family,small,good,covers⟩
    exact SigmaCompactSpace.of_countable family small (fun K member => (good K member).2) covers
abbrev OmitClosedUnderRegularOrHausdorffSeparation := @problem_8_1_113_c

theorem problem_8_1_125 [RegularSpace X] [LocallyCompactSpace X]
    [LindelofSpace X] : Hemicompact X := by
  by_cases compact : CompactSpace X
  · refine ⟨{univ},countable_singleton _,?_,fun S _ => ⟨univ,rfl,subset_univ S⟩⟩
    rintro _ rfl
    exact ⟨isClosed_univ,isCompact_univ⟩
  haveI := not_compactSpace_iff.mp compact
  haveI := theorem_8_1_2_regular.mpr (inferInstance : LocallyCompactSpace X)
  exact problem_8_1_113_a.mpr (problem_5_4_201 (problem_8_1_113_c.mp problem_8_1_124)
    univ_mem isCompact_univ)
abbrev RegularLocallyCompactLindelofHemicompact := @problem_8_1_125

theorem problem_8_1_129 (hemi : Hemicompact X) (kc : CompactSetsClosed X)
    {x : X} (first : FirstCountableAt x) : ∃ K : Set X, IsCompact K ∧ K ∈ 𝓝 x := by
  obtain ⟨V,shrinks,around,basis⟩ := problem_3_1_7 first
  obtain ⟨W,_,near,refines⟩ := problem_3_1_7 (problem_8_1_113_a.mp hemi)
  choose K valid inside using fun n => hasBasis_nhds_infty.mem_iff.mp (near _ (mem_range_self n))
  by_contra noNeighborhood
  have choices (n : ℕ) : ∃ y ∈ V n, y ∉ K n := by
    by_contra! contained
    exact noNeighborhood ⟨_,(valid n).2,mem_of_superset (around _ (mem_range_self n)) contained⟩
  choose sequence visits escapes using choices
  have converges : Tendsto sequence atTop (𝓝 x) := by
    intro N neighborhood
    obtain ⟨_,⟨n,rfl⟩,smaller⟩ := basis N neighborhood
    exact eventually_atTop.mpr ⟨n, fun m later => smaller (shrinks later (visits m))⟩
  have compact := converges.isCompact_insert_range
  obtain ⟨_,⟨n,rfl⟩,avoids⟩ := refines _
    ((isOpen_compl_image_coe.mpr ⟨kc _ compact,compact⟩).mem_nhds infty_notMem_image_coe)
  exact avoids (inside n (.inl (mem_image_of_mem _ (escapes n))))
    (mem_image_of_mem _ (.inr (mem_range_self n)))
abbrev CountableCharacterInHemicompactKC := @problem_8_1_129

theorem problem_8_1_112_b [T2Space X] (hemi : Hemicompact X)
    {x : X} (first : FirstCountableAt x) : ∃ K : Set X, IsCompact K ∧ K ∈ 𝓝 x :=
  problem_8_1_129 hemi example_5_4_4_a first
abbrev HemicompactHausdorffPointHasCompactNeighborhood := @problem_8_1_112_b

theorem problem_8_1_129_local [FirstCountableTopology X] (hemi : Hemicompact X)
    (kc : CompactSetsClosed X) (separation : T2Space X ∨ RegularSpace X) :
    LocallyCompactSpace X :=
  (p104_l42 X separation).1.mpr ⟨fun _ => problem_8_1_129 hemi kc inferInstance⟩
abbrev FirstCountableHemicompactSeparatedLocal := @problem_8_1_129_local

theorem problem_8_1_112_c : SigmaCompactSpace RationalCopy ∧ ¬ Hemicompact RationalCopy := by
  haveI : Countable RationalCopy := (countable_range ((↑) : ℚ → ℝ)).to_subtype
  refine ⟨?_,fun hemi => p104_l51.2 (problem_8_1_129_local hemi example_5_4_4_a
    (.inl inferInstance))⟩
  obtain ⟨family,small,finite,cover⟩ := (example_8_1_4_finite (univ : Set RationalCopy)).mpr
    (Set.to_countable _)
  exact SigmaCompactSpace.of_countable _ small (fun K member => (finite K member).isCompact) cover
abbrev RationalLineSigmaCompactNotHemicompact := problem_8_1_112_c

theorem problem_8_1_113_d : Countable (OnePoint RationalCopy) ∧
    ¬ FirstCountableAt (∞ : OnePoint RationalCopy) := by
  haveI : Countable RationalCopy := (countable_range ((↑) : ℚ → ℝ)).to_subtype
  exact ⟨show Countable (Option RationalCopy) by infer_instance,
    mt problem_8_1_113_a.mpr problem_8_1_112_c.2⟩
abbrev CountableRationalExtensionNotFirstCountable := problem_8_1_113_d

theorem problem_8_1_114 : CompactSpace (OnePoint RationalCopy) ∧
    T1Space (OnePoint RationalCopy) ∧ IsGδ ({∞} : Set (OnePoint RationalCopy)) ∧
    ¬ FirstCountableAt (∞ : OnePoint RationalCopy) ∧ ¬ RegularSpace (OnePoint RationalCopy) :=
  ⟨inferInstance,inferInstance,problem_8_1_113_c.mp problem_8_1_112_c.1,problem_8_1_113_d.2,
    fun regular => problem_8_1_6.2 theorem_5_4_11_a⟩
abbrev CompactTOneGDeltaWithoutCountableCharacter := problem_8_1_114

end Wilansky.TopologyForAnalysis.Chapter08
