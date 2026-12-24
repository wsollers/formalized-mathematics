import Wilansky.TopologyForAnalysis.Chapter05.CompactificationExamples
import Wilansky.TopologyForAnalysis.Chapter05.CompactFilters
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.SetTheory.ZFC.Basic

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Topology Filter OnePoint Chapter02 Chapter05
universe u
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

abbrev p158_l08 := OnePoint
abbrev AlexandroffExtension := p158_l08

theorem p158_l09 (U : Set (OnePoint X)) :
    IsOpen U ↔ IsOpen (((↑) : X → OnePoint X) ⁻¹' U) ∧
      (∞ ∈ U → IsCompact (((↑) : X → OnePoint X) ⁻¹' U)ᶜ) :=
  OnePoint.isOpen_def.trans and_comm
abbrev OnePointOpenSets := @p158_l09

theorem p158_l11 [T2Space X] (K : Set X) :
    IsOpen (((↑) : X → OnePoint X) '' K)ᶜ ↔ IsCompact K :=
  OnePoint.isOpen_compl_image_coe.trans ⟨And.right,fun compact => ⟨compact.isClosed,compact⟩⟩
abbrev HausdorffCompactComplements := @p158_l11

theorem example_8_1_2 (X : Type*) : ∃ point : OnePoint X,
    point ∉ range ((↑) : X → OnePoint X) := ⟨∞,infty_notMem_range_coe⟩
abbrev FreshPointOutsideOriginalCopy := example_8_1_2

theorem p158_l26 (x : ZFSet.{u}) : x ∉ x ∧ ∃ y : ZFSet.{u}, y ∉ x :=
  ⟨ZFSet.mem_irrefl x,x,ZFSet.mem_irrefl x⟩
abbrev FreshSetByFoundation := p158_l26

theorem p158_l32 : comap ((↑) : X → OnePoint X) (𝓝 ∞) = coclosedCompact X :=
  comap_coe_nhds_infty
abbrev InfinityTraceFilter := @p158_l32

theorem theorem_8_1_1 : CompactSpace (OnePoint X) ∧
    IsOpenEmbedding ((↑) : X → OnePoint X) ∧
    (CompactSpace X → IsOpen ({∞} : Set (OnePoint X))) ∧
    (NoncompactSpace X → DenseRange ((↑) : X → OnePoint X)) := by
  refine ⟨inferInstance,isOpenEmbedding_coe,fun compact => ?_,fun _ => denseRange_coe⟩
  rw [OnePoint.isOpen_def,coe_preimage_infty,compl_empty]
  exact ⟨fun _ => isCompact_univ,isOpen_empty⟩
abbrev CompactExtensionAndDensityDichotomy := @theorem_8_1_1

theorem p160_l05 (h : X ≃ₜ Y) :
    ∃ H : OnePoint X ≃ₜ OnePoint Y, H ∞ = ∞ ∧ ∀ x : X, H x = ↑(h x) :=
  ⟨h.onePointCongr,rfl,fun _ => rfl⟩
abbrev RelabelOnePointExtension := @p160_l05

theorem p157_l06 (X : Type u) [TopologicalSpace X] :
    ∃ K : Type u, ∃ _ : TopologicalSpace K, CompactSpace K ∧
      ∃ p : K, Nonempty (X ≃ₜ (↥({p}ᶜ : Set K))) := by
  refine ⟨OnePoint X, inferInstance, inferInstance, ∞, ?_⟩
  rw [compl_infty]
  exact ⟨isOpenEmbedding_coe.isEmbedding.toHomeomorph⟩
abbrev UniversalCompactAmbientSpace := p157_l06

theorem p157_l11 [LocallyCompactSpace X] [T2Space X] :
    T2Space (OnePoint X) ∧ CompletelyRegularSpace X := by
  haveI : CompletelyRegularSpace (OnePoint X) := theorem_5_4_7_b.2.2
  exact ⟨inferInstance, isOpenEmbedding_coe.isEmbedding.isInducing.completelyRegularSpace⟩
abbrev LocallyCompactHausdorffCompletelyRegular := @p157_l11

abbrev p157_l17 := Chapter05.p097_l07
abbrev LindelofNotHereditary := p157_l17

theorem p159_l03 {F : Set (OnePoint X)} (closed : IsClosed F) :
    IsClosed (((↑) : X → OnePoint X) ⁻¹' F) := closed.preimage continuous_coe
abbrev ClosedTracesInOriginalSpace := @p159_l03

private theorem localOfLocalExtension [LocallyCompactSpace (OnePoint X)] :
    LocallyCompactSpace X :=
  isOpenEmbedding_coe.isEmbedding.toHomeomorph.locallyCompactSpace_iff.mpr
    (theorem_5_4_12 isOpen_range_coe)

theorem theorem_8_1_2_regular [NoncompactSpace X] [RegularSpace X] :
    RegularSpace (OnePoint X) ↔ LocallyCompactSpace X := by
  constructor
  · intro regular
    haveI : LocallyCompactSpace (OnePoint X) := theorem_5_4_11_a
    exact localOfLocalExtension
  · intro localSpace
    apply RegularSpace.of_exists_mem_nhds_isClosed_subset
    intro point N near
    induction point using OnePoint.rec with
    | infty =>
      obtain ⟨K,⟨_,compact⟩,bound⟩ := hasBasis_nhds_infty.mem_iff.mp near
      rw [← compl_image_coe] at bound
      obtain ⟨L,large,inside⟩ := exists_compact_superset compact
      have around := (isOpen_compl_image_coe.mpr ⟨isClosed_closure,large.closure⟩).mem_nhds
        infty_notMem_image_coe
      exact ⟨_,mem_of_superset around
        (compl_subset_compl.mpr (image_mono (interior_subset.trans subset_closure))),
        (isOpen_image_coe.mpr (isOpen_interior (s := L))).isClosed_compl,
        (compl_subset_compl.mpr (image_mono inside)).trans bound⟩
    | coe x =>
      rw [nhds_coe_eq,mem_map] at near
      obtain ⟨K,⟨around,compact,closed⟩,inside⟩ := (isCompact_isClosed_basis_nhds x).mem_iff.mp near
      refine ⟨_,?_,isClosed_image_coe.mpr ⟨closed,compact⟩,image_subset_iff.mpr inside⟩
      rw [nhds_coe_eq,mem_map,preimage_image_eq _ coe_injective]; exact around
abbrev RegularOnePointCriterion := @theorem_8_1_2_regular

theorem theorem_8_1_2_hausdorff [NoncompactSpace X] [T2Space X] :
    T2Space (OnePoint X) ↔ LocallyCompactSpace X := by
  constructor
  · intro separated
    haveI : LocallyCompactSpace (OnePoint X) := theorem_5_4_11_b
    exact localOfLocalExtension
  · intro localSpace; infer_instance
abbrev HausdorffOnePointCriterion := @theorem_8_1_2_hausdorff

theorem lemma_8_1_1 [T2Space X] [CompactSpace Y] (bijection : X ≃ Y) (point : X)
    (inverse : ContinuousOn bijection.symm {bijection point}ᶜ) :
    ContinuousAt bijection point := by
  apply tendsto_def.mpr
  intro N near
  obtain ⟨U,inside,opened,member⟩ := mem_nhds_iff.mp near
  have away : Uᶜ ⊆ {bijection point}ᶜ := compl_subset_compl.mpr (singleton_subset_iff.mpr member)
  have closed := (opened.isClosed_compl.isCompact.image_of_continuousOn (inverse.mono away)).isClosed
  have equality : bijection.symm '' Uᶜ = (bijection ⁻¹' U)ᶜ := by
    ext x; simp [Equiv.symm_apply_eq]
  rw [equality] at closed
  exact mem_of_superset (isClosed_compl_iff.mp closed |>.mem_nhds member)
    (preimage_mono inside)
abbrev PuncturedInverseContinuity := @lemma_8_1_1

theorem theorem_8_1_3 [CompactSpace Y] [T2Space Y] (point : Y)
    (_nonisolated : ¬ IsOpen ({point} : Set Y)) :
    ∃ identify : OnePoint (↥({point}ᶜ : Set Y)) ≃ₜ Y,
      identify ∞ = point ∧ ∀ x : ↥({point}ᶜ : Set Y), identify x = x.val :=
  ⟨equivOfIsEmbeddingOfRangeEq point Subtype.val IsEmbedding.subtypeVal
    Subtype.range_coe, rfl, fun _ => rfl⟩
abbrev RestoreRemovedNonisolatedPoint := @theorem_8_1_3

def example_8_1_1 : OnePoint (↥(Ioc (0 : ℝ) 1)) ≃ₜ unitInterval := by
  let inclusion : Ioc (0 : ℝ) 1 → unitInterval :=
    fun x => ⟨x, x.property.1.le, x.property.2⟩
  apply equivOfIsEmbeddingOfRangeEq 0 inclusion
  · exact IsEmbedding.subtypeVal.codRestrict unitInterval
      (fun x => ⟨x.property.1.le,x.property.2⟩)
  · ext y
    constructor
    · rintro ⟨x,rfl⟩ equal
      exact x.property.1.ne' (congrArg Subtype.val (show inclusion x = 0 from equal))
    · intro nonzero
      exact ⟨⟨y,lt_of_le_of_ne y.property.1 (fun equal =>
        nonzero (Subtype.ext equal.symm)),y.property.2⟩,Subtype.ext rfl⟩
abbrev RestoreLeftEndpoint := example_8_1_1

theorem problem_8_1_4 [T1Space X] : T1Space (OnePoint X) := inferInstance
abbrev OnePointPreservesClosedPoints := @problem_8_1_4

abbrev problem_8_1_6 := Chapter05.p104_l47
abbrev CompactButNotLocallyCompactRationalExtension := problem_8_1_6

theorem problem_8_1_106 : T1Space (OnePoint RationalCopy) ∧
    IsOpen (range ((↑) : RationalCopy → OnePoint RationalCopy)) ∧
    ¬ LocallyCompactSpace (OnePoint RationalCopy) ∧ ¬ LocallyCompactSpace RationalCopy :=
  ⟨inferInstance,isOpen_range_coe,problem_8_1_6.2,Chapter05.p104_l51.2⟩
abbrev MissingLocalCompactnessOfAmbientSpace := problem_8_1_106

abbrev problem_8_1_121_def (x : X) := OnePoint (↥({x}ᶜ : Set X))
abbrev NoPointExtension := @problem_8_1_121_def

end Wilansky.TopologyForAnalysis.Chapter08
