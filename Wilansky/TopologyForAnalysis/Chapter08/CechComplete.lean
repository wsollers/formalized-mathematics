import Wilansky.TopologyForAnalysis.Chapter08.Comparison

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Topology
universe u
variable {X : Type u} [TopologicalSpace X]

def problem_8_4_105_def (X : Type u) [TopologicalSpace X] :=
  ∃ K : Type u, ∃ _ : TopologicalSpace K, CompactSpace K ∧ T2Space K ∧
    ∃ e : X → K, IsEmbedding e ∧ IsGδ (range e)
abbrev CechComplete := problem_8_4_105_def

theorem problem_8_4_105 [LocallyCompactSpace X] [T2Space X] : CechComplete X :=
  ⟨OnePoint X,inferInstance,inferInstance,inferInstance,(↑),
    OnePoint.isOpenEmbedding_coe.isEmbedding,OnePoint.isOpen_range_coe.isGδ⟩
abbrev LocallyCompactImpliesCechComplete := @problem_8_4_105

theorem problem_8_4_106 (complete : CechComplete X) : IsGδ (range (eta (X := X))) := by
  obtain ⟨K,top,compact,separated,e,embedding,delta⟩ := complete
  haveI : T35Space X := embedding.t35Space
  let extension := extendCompact (⟨e,embedding.continuous⟩ : C(X,K))
  have agrees (x : X) : extension (eta x) = e x := extendCompact_eta _ _
  have restricted : IsEmbedding ((range eta).restrict extension) := by
    have equality : (range eta).restrict extension = e ∘ etaEmbedding.toHomeomorph.symm := by
      funext z
      obtain ⟨x,rfl⟩ := etaEmbedding.toHomeomorph.surjective z
      rw [Function.comp_apply,Homeomorph.symm_apply_apply]
      exact agrees x
    rw [equality]; exact embedding.comp (Homeomorph.isEmbedding _)
  have apart := Chapter04.lemma_4_3_1 etaDense extension.continuous restricted
  have equality : extension ⁻¹' range e = range eta := by
    ext z
    constructor
    · rintro ⟨x,hit⟩
      by_contra outside
      exact disjoint_left.mp apart (mem_image_of_mem extension outside)
        ⟨eta x,mem_range_self x,(agrees x).trans hit⟩
    · rintro ⟨x,rfl⟩; exact ⟨x,(agrees x).symm⟩
  exact equality ▸ delta.preimage extension.continuous
abbrev CechCompleteCopyGDeltaInBeta := @problem_8_4_106

theorem problem_8_4_107 (complete : CechComplete X) {D : Set X} (closed : IsClosed D) :
    CechComplete D := by
  obtain ⟨K,top,compact,separated,e,embedding,delta⟩ := complete
  let L := closure (e '' D)
  let j : D → L := fun x => ⟨e x,subset_closure (mem_image_of_mem _ x.property)⟩
  refine ⟨L,inferInstance,isCompact_iff_compactSpace.mp isClosed_closure.isCompact,
    inferInstance,j,(embedding.comp IsEmbedding.subtypeVal).codRestrict _ _,?_⟩
  have equality : range j = (Subtype.val : L → K) ⁻¹' range e := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩; exact mem_range_self x.val
    · rintro ⟨x,hit⟩
      have adherent : x ∈ closure D := by
        rw [embedding.closure_eq_preimage_closure_image,mem_preimage,hit]; exact z.property
      exact ⟨⟨x,closed.closure_subset adherent⟩,Subtype.ext hit⟩
  rw [equality]; exact delta.preimage continuous_subtype_val
abbrev CechCompleteClosedSubspace := @problem_8_4_107

theorem problem_8_4_108 (complete : CechComplete X) {D : Set X} (subset : IsGδ D) :
    CechComplete D := by
  obtain ⟨K,top,compact,separated,e,embedding,delta⟩ := complete
  obtain ⟨U,opened,equality⟩ := subset.eq_iInter_nat
  choose V openAmbient trace using fun n => embedding.isInducing.isOpen_iff.mp (opened n)
  refine ⟨K,top,compact,separated,e ∘ Subtype.val,embedding.comp IsEmbedding.subtypeVal,?_⟩
  rw [range_comp,Subtype.range_coe]
  have description : e '' D = range e ∩ ⋂ n, V n := by
    rw [equality]
    ext z
    constructor
    · rintro ⟨x,member,rfl⟩
      exact ⟨mem_range_self x,mem_iInter.mpr fun n =>
        show x ∈ e ⁻¹' V n by rw [trace]; exact mem_iInter.mp member n⟩
    · rintro ⟨⟨x,rfl⟩,member⟩
      exact ⟨x,mem_iInter.mpr fun n => by rw [← trace]; exact mem_iInter.mp member n,rfl⟩
  rw [description]; exact delta.inter (IsGδ.iInter fun n => (openAmbient n).isGδ)
abbrev CechCompleteGDeltaSubspace := @problem_8_4_108

end Wilansky.TopologyForAnalysis.Chapter08
