import Wilansky.TopologyForAnalysis.Appendix.ClosedSplits
import Wilansky.TopologyForAnalysis.Appendix.OrdinalExamples
import Wilansky.TopologyForAnalysis.Chapter08.FiniteTests

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Topology TopologicalSpace Ordinal Cardinal Chapter04 Chapter06 Chapter08 Chapter14
open scoped Cardinal
local notation "W" => CountableOrdinals
local notation "W₊" => ClosedOrdinalInterval

-- The index of a finite point is an actual index. Its compact summand
-- already contains every limit in the open fibre over that index.
private theorem realcompactSum {I : Type} [TopologicalSpace I] [DiscreteTopology I]
    (real : Realcompact I) (pieces : I → Type*) [∀ i, TopologicalSpace (pieces i)]
    [∀ i, T2Space (pieces i)] [∀ i, CompactSpace (pieces i)] :
    T35Space (Σ i, pieces i) ∧ Realcompact (Σ i, pieces i) := by
  have compact (i : I) : IsCompact (range (Sigma.mk i : pieces i → Sigma pieces)) :=
    isCompact_range continuous_sigmaMk
  haveI : WeaklyLocallyCompactSpace (Sigma pieces) := by
    constructor
    rintro ⟨i,x⟩
    exact ⟨_,compact i,isOpen_range_sigmaMk.mem_nhds (mem_range_self x)⟩
  haveI : T35Space (Sigma pieces) := p382_l87
  let index : C(Sigma pieces,I) := ⟨Sigma.fst,continuous_sigma_iff.mpr fun _ => continuous_const⟩
  obtain ⟨F,agrees⟩ := extendFromUpsilon real index
  refine ⟨inferInstance,Subset.antisymm (fun p finite => ?_) p180_l43⟩
  let z : Upsilon (Sigma pieces) := ⟨p,finite⟩
  have opened : IsOpen (F ⁻¹' {F z}) := (isOpen_discrete _).preimage F.continuous
  have near := (upsilonDense (X := Sigma pieces)).subset_closure_image_preimage_of_isOpen
    opened (show z ∈ F ⁻¹' {F z} from rfl)
  have inside : upsilonMap ⁻¹' (F ⁻¹' {F z}) ⊆
      range (Sigma.mk (F z) : pieces (F z) → Sigma pieces) := by
    rw [range_sigmaMk]
    exact fun x hit => (congrFun agrees x).symm.trans hit
  obtain ⟨x,_,equal⟩ := closure_minimal (image_mono inside)
    ((compact (F z)).image upsilonContinuous).isClosed near
  exact ⟨x,congrArg Subtype.val equal⟩

theorem p374_l78 : T4Space W ∧ ¬ Realcompact W ∧
    ∃ (X : Type 1) (_ : TopologicalSpace X), T35Space X ∧ Realcompact X ∧
      ∃ q : X → W, IsQuotientMap q := by
  let D := (ω₁ : Ordinal.{0}).ToType
  letI : TopologicalSpace D := ⊥
  haveI : DiscreteTopology D := ⟨rfl⟩
  have real : Realcompact D := problem_8_6_111 (by
    unfold D
    rw [mk_toType,Ordinal.card_omega]
    exact aleph_one_le_continuum)
  let bound : D ≃o W := Ordinal.ToType.mk.symm
  let U (i : D) := (Subtype.val : W → Ordinal) ⁻¹' Iic (bound i).val
  have opened (i) : IsOpen (U i) := (p387_l70 (bound i).val).2.preimage continuous_subtype_val
  haveI : ∀ i, CompactSpace (U i) := by
    intro i
    apply isCompact_iff_compactSpace.mp
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    unfold U
    rw [image_preimage_eq_of_subset]
    · exact compactOrdinalSegment _
    · intro a member
      exact ⟨⟨a,(mem_Iic.mp member).trans_lt (mem_Iio.mp (bound i).property)⟩,rfl⟩
  obtain ⟨separated,sumReal⟩ := realcompactSum real (fun i => ↥(U i))
  let q : (Σ i, U i) → W := fun x => x.2.val
  have regular : Continuous q := continuous_sigma_iff.mpr fun _ => continuous_subtype_val
  have mapsOpen : IsOpenMap q := isOpenMap_sigma.mpr fun i => (opened i).isOpenMap_subtype_val
  refine ⟨p383_l32,p340_l25,_,inferInstance,separated,sumReal,q,mapsOpen.isQuotientMap regular ?_⟩
  intro x
  obtain ⟨i,rfl⟩ := bound.surjective x
  exact ⟨⟨i,bound i,mem_Iic.mpr le_rfl⟩,rfl⟩
abbrev RealcompactSumWithNonrealcompactNormalQuotient := p374_l78

theorem p374_l89 : Realcompact W₊ ∧
    SimpleExtension inferInstance {endpoint} < (inferInstance : TopologicalSpace W₊) ∧
    @T35Space W₊ (SimpleExtension inferInstance {endpoint}) ∧
    ¬ @Realcompact W₊ (SimpleExtension inferInstance {endpoint}) := by
  haveI : CompactSpace W₊ := p339_l36.1
  have finer : SimpleExtension inferInstance {endpoint} ≤ (inferInstance : TopologicalSpace W₊) :=
    inf_le_left
  have separated : @T35Space W₊ (SimpleExtension inferInstance {endpoint}) :=
    @T35Space.mk W₊ (SimpleExtension inferInstance {endpoint}) (problem_4_1_4_a finer inferInstance)
      (p357_l26 (S := {endpoint}) isClosed_singleton)
  refine ⟨p180_l53,lt_of_le_of_ne finer (fun same => p340_l03 (p111_l23.mp same)),
    separated,fun real => p340_l25 ?_⟩
  have outside : @Realcompact ↥({endpoint}ᶜ : Set W₊)
      (induced Subtype.val (SimpleExtension inferInstance {endpoint})) := by
    letI := SimpleExtension (inferInstance : TopologicalSpace W₊) {endpoint}
    haveI := separated
    exact problem_8_6_110 real (extraOpen _ _).isClosed_compl
  rw [extensionComplementTrace] at outside
  have realRange : Realcompact (range includeOrdinal) := by
    rw [includeOrdinalRange]
    exact outside
  let h := includeOrdinalEmbedding.toHomeomorph
  exact lemma_8_6_3 realRange ⟨h,h.continuous⟩ ⟨h.symm,h.symm.continuous⟩ h.symm_apply_apply
abbrev IsolatingOrdinalEndpointDestroysRealcompactness := p374_l89

end Wilansky.TopologyForAnalysis.Appendix
