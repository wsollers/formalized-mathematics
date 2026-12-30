import Wilansky.TopologyForAnalysis.Chapter08.Remainders
import Wilansky.TopologyForAnalysis.Chapter08.Adjunctions
import Wilansky.TopologyForAnalysis.Chapter06.SimpleExtensions

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Topology Filter Chapter03 Chapter06
universe u v
variable {X : Type u} [original : TopologicalSpace X]

def openBasesCluster (X : Type u) [TopologicalSpace X] :=
  ∀ B : Set (Set X), IsFilterBase B → (∀ U ∈ B, IsOpen U) →
    ∃ x, ∀ U ∈ B, x ∈ closure U

def closedInOneMorePoint (X : Type u) [TopologicalSpace X] :=
  ∀ (Y : Type u) [TopologicalSpace Y] [T2Space Y] (e : X → Y),
    IsEmbedding e → ∀ y, range e = {y}ᶜ → IsClosed (range e)

theorem problem_8_3_206_ac (absolute : AbsolutelyClosed.{u,u} X) :
    closedInOneMorePoint X :=
  fun _ _ _ e embedding _ _ => absolute.2 _ e embedding
abbrev AbsoluteClosednessTestsOnePointSuperspaces := @problem_8_3_206_ac

def filterExtension (F : Filter X) : TopologicalSpace (Option X) :=
  specialPoint X (· ∈ F) univ_mem
    (fun _ _ => inter_mem) (fun _ _ inside near => mem_of_superset near inside)

theorem filterExtensionHausdorff [T2Space X] (F : Filter X)
    (escapes : ∀ x, ∃ U ∈ F, IsOpen U ∧ x ∉ closure U) :
    @T2Space (Option X) (filterExtension F) := by
  letI := filterExtension F
  have lift (U : Set X) (regular : IsOpen U) : IsOpen (some '' U) :=
    ⟨by rwa [preimage_image_eq U (Option.some_injective X)],by simp⟩
  have separate (x : X) : ∃ U V : Set (Option X), IsOpen U ∧ IsOpen V ∧
      none ∈ U ∧ some x ∈ V ∧ Disjoint U V := by
    obtain ⟨S,member,opened,away⟩ := escapes x
    have trace : some ⁻¹' insert none (some '' S) = S := by
      ext y
      simp
    refine ⟨insert none (some '' S),some '' (closure S)ᶜ,
      ⟨by rw [trace]; exact opened,fun _ => mem_of_superset member trace.ge⟩,
      lift _ isClosed_closure.isOpen_compl,mem_insert _ _,mem_image_of_mem _ away,?_⟩
    apply disjoint_left.mpr
    rintro _ hit ⟨y,missing,rfl⟩
    have inside : y ∈ S := by simpa using hit
    exact missing (subset_closure inside)
  constructor
  rintro (_|x) (_|y) different
  · exact (different rfl).elim
  · exact separate y
  · obtain ⟨U,V,first,second,left,right,apart⟩ := separate x
    exact ⟨V,U,second,first,right,left,apart.symm⟩
  · obtain ⟨U,V,first,second,left,right,apart⟩ :=
      t2_separation (show x ≠ y from fun same => different (congrArg some same))
    exact ⟨_,_,lift U first,lift V second,mem_image_of_mem _ left,mem_image_of_mem _ right,
      disjoint_image_of_injective (Option.some_injective X) apart⟩

theorem problem_8_3_206_cb [T2Space X] (test : closedInOneMorePoint X) :
    openBasesCluster X := by
  intro B base opened
  by_contra! fails
  let F := BaseFilter base
  letI := filterExtension F
  have embedding : IsEmbedding (some : X → Option X) := specialEmbedding _ _ _ _
  haveI : T2Space (Option X) := by
    apply filterExtensionHausdorff F
    intro x
    obtain ⟨S,member,away⟩ := fails x
    exact ⟨S,⟨S,member,Subset.rfl⟩,opened S member,away⟩
  have closed := test _ _ embedding none (by ext y; cases y <;> simp)
  obtain ⟨S,member,inside⟩ := closed.isOpen_compl.2 (by simp)
  obtain ⟨x,hit⟩ := base.nonempty _ member
  exact inside hit (mem_range_self x)
abbrev OnePointClosednessForcesOpenBaseClusters := @problem_8_3_206_cb

theorem problem_8_3_206_ba [T2Space X] (clusters : openBasesCluster X) :
    AbsolutelyClosed.{u,v} X := by
  refine ⟨inferInstance,fun Y top separated e embedding => isClosed_of_closure_subset ?_⟩
  intro y adherent
  let B := {S : Set X | ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ e ⁻¹' U = S}
  have base : IsFilterBase B := by
    refine ⟨⟨_,univ,isOpen_univ,mem_univ _,rfl⟩,?_,?_⟩
    · rintro _ ⟨U,opened,hit,rfl⟩
      obtain ⟨_,inside,x,rfl⟩ := mem_closure_iff.mp adherent _ opened hit
      exact ⟨x,inside⟩
    · rintro _ ⟨U,left,first,rfl⟩ _ ⟨V,right,second,rfl⟩
      exact ⟨_,⟨U ∩ V,left.inter right,⟨first,second⟩,rfl⟩,Subset.rfl⟩
  obtain ⟨x,cluster⟩ := clusters B base (by
    rintro _ ⟨U,opened,_,rfl⟩; exact opened.preimage embedding.continuous)
  refine ⟨x,?_⟩
  by_contra different
  obtain ⟨U,V,left,right,first,second,apart⟩ := t2_separation different
  obtain ⟨z,a,b⟩ := mem_closure_iff.mp (cluster _ ⟨V,right,second,rfl⟩)
    _ (left.preimage embedding.continuous) first
  exact disjoint_left.mp apart a b
abbrev OpenBaseClustersForceAbsoluteClosedness := @problem_8_3_206_ba

theorem problem_8_3_207_absolute [CompactSpace X] [T2Space X] {S : Set X}
    (dense : Dense S) : @AbsolutelyClosed.{u,v} X (SimpleExtension original S) := by
  have separated : @T2Space X (SimpleExtension original S) :=
    t2Space_antitone inf_le_left inferInstance
  apply @problem_8_3_206_ba.{u,v} X (SimpleExtension original S) separated
  intro B base opened
  haveI := baseProper base
  obtain ⟨x,cluster⟩ := exists_clusterPt_of_compactSpace (BaseFilter base)
  refine ⟨x,fun U member => ?_⟩
  have contained := @subset_closure X (SimpleExtension original S) U
  rw [denseOpenClosure dense (opened U member)] at contained ⊢
  exact closure_minimal contained isClosed_closure
    (cluster.mem_closure_of_mem U ⟨U,member,Subset.rfl⟩)
abbrev DenseSimpleExtensionAbsolutelyClosed := @problem_8_3_207_absolute

theorem problem_8_3_207_noncompact [Nonempty X] [T2Space X] {S : Set X}
    (dense : Dense S) (codense : Dense Sᶜ) :
    ¬ @CompactSpace X (SimpleExtension original S) := by
  have separated : @T2Space X (SimpleExtension original S) :=
    t2Space_antitone inf_le_left inferInstance
  intro compact
  apply p111_l26 dense _ (by
    letI : TopologicalSpace X := SimpleExtension original S
    infer_instance)
  intro opened
  obtain ⟨_,inside,away⟩ := codense.inter_open_nonempty _ opened dense.nonempty
  exact away inside
abbrev DenseCodenseSimpleExtensionNoncompact := @problem_8_3_207_noncompact

theorem problem_8_3_207_counterexample :
    Dense (∅ : Set Empty) ∧ Dense (∅ : Set Empty)ᶜ ∧
      @CompactSpace Empty (SimpleExtension inferInstance ∅) := by
  refine ⟨fun x => isEmptyElim x,fun x => isEmptyElim x,?_⟩
  letI : TopologicalSpace Empty := SimpleExtension inferInstance ∅
  infer_instance
abbrev EmptySimpleExtensionRemainsCompact := problem_8_3_207_counterexample

theorem problem_8_3_208 [T3Space X] (absolute : AbsolutelyClosed.{u,u} X) : CompactSpace X := by
  have clusters := problem_8_3_206_cb (problem_8_3_206_ac absolute)
  apply isCompact_univ_iff.mp
  intro F proper _
  let B := {U : Set X | U ∈ F ∧ IsOpen U}
  have base : IsFilterBase B :=
    ⟨⟨univ,univ_mem,isOpen_univ⟩,fun _ member => nonempty_of_mem member.1,
      fun U left V right => ⟨U ∩ V,⟨inter_mem left.1 right.1,left.2.inter right.2⟩,Subset.rfl⟩⟩
  obtain ⟨x,cluster⟩ := clusters B base (fun _ member => member.2)
  refine ⟨x,mem_univ _,clusterPt_iff_forall_mem_closure.mpr fun A member => ?_⟩
  by_contra missing
  obtain ⟨K,near,closed,inside⟩ :=
    exists_mem_nhds_isClosed_subset (isClosed_closure.isOpen_compl.mem_nhds missing)
  have large : Kᶜ ∈ F := mem_of_superset member fun y hit inK => inside inK (subset_closure hit)
  obtain ⟨y,hit,away⟩ := mem_closure_iff_nhds.mp (cluster _ ⟨large,closed.isOpen_compl⟩) _ near
  exact away hit
abbrev RegularAbsolutelyClosedSpacesCompact := @problem_8_3_208

end Wilansky.TopologyForAnalysis.Chapter08
