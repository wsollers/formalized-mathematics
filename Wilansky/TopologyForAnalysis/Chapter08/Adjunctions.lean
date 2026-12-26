import Wilansky.TopologyForAnalysis.Chapter08.CompactTests
import Wilansky.TopologyForAnalysis.Chapter08.Hemicompact

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Topology TopologicalSpace Filter Chapter02 Chapter03 Chapter04 Chapter05
open OnePoint hiding some
variable {X : Type*} [TopologicalSpace X]

def specialPoint (X : Type*) [TopologicalSpace X] (large : Set X → Prop)
    (full : large univ) (meet : ∀ S T, large S → large T → large (S ∩ T))
    (up : ∀ S T, S ⊆ T → large S → large T) : TopologicalSpace (Option X) where
  IsOpen U := IsOpen (some ⁻¹' U) ∧ (none ∈ U → large (some ⁻¹' U))
  isOpen_univ := ⟨isOpen_univ,fun _ => full⟩
  isOpen_inter _ _ first second :=
    ⟨first.1.inter second.1,fun hit => meet _ _ (first.2 hit.1) (second.2 hit.2)⟩
  isOpen_sUnion family opened := by
    refine ⟨by rw [preimage_sUnion]; exact isOpen_biUnion fun U member => (opened U member).1,?_⟩
    rintro ⟨U,member,hit⟩
    exact up _ _ (preimage_mono (subset_sUnion_of_mem member)) ((opened U member).2 hit)

theorem specialEmbedding (large : Set X → Prop) (full meet up) :
    @IsEmbedding X (Option X) _ (specialPoint X large full meet up) some := by
  letI := specialPoint X large full meet up
  refine ⟨⟨TopologicalSpace.ext_iff.2 fun U => ?_⟩,Option.some_injective X⟩
  constructor
  · intro opened
    have same := preimage_image_eq U (Option.some_injective X)
    exact ⟨some '' U,⟨by rwa [same],by simp⟩,same⟩
  · rintro ⟨V,opened,rfl⟩; exact opened.1

def excludedExtension (X : Type*) [TopologicalSpace X] :=
  specialPoint X (· = univ) rfl (by rintro _ _ rfl rfl; simp)
    (by rintro _ _ inside rfl; exact eq_univ_of_univ_subset inside)

theorem problem_8_1_1_hint {U : Set (Option X)} (opened : IsOpen[excludedExtension X] U)
    (hit : none ∈ U) : U = univ := by
  apply eq_univ_of_forall
  rintro (_ | x)
  · exact hit
  · exact show x ∈ some ⁻¹' U by rw [opened.2 hit]; trivial
abbrev SpecialPointSeesOnlyWholeSpace := @problem_8_1_1_hint

theorem problem_8_1_1 : @IsEmbedding X (Option X) _ (excludedExtension X) some ∧
    @NormalSpace (Option X) (excludedExtension X) := by
  letI := excludedExtension X
  refine ⟨specialEmbedding _ _ _ _,⟨?_⟩⟩
  intro A B left right apart
  have shrink {S : Set (Option X)} (closed : IsClosed S) (miss : none ∉ S) : S = ∅ :=
    compl_univ_iff.mp (problem_8_1_1_hint closed.isOpen_compl miss)
  by_cases hit : none ∈ A
  · rw [shrink right (disjoint_left.mp apart hit)]
    exact ⟨univ,∅,isOpen_univ,isOpen_empty,subset_univ _,Subset.rfl,by simp⟩
  · rw [shrink left hit]
    exact ⟨∅,univ,isOpen_empty,isOpen_univ,Subset.rfl,subset_univ _,by simp⟩
abbrev EmbedInNormalSpace := @problem_8_1_1

theorem problem_8_1_1_note {Y : Type*} [TopologicalSpace Y] [T4Space Y]
    (f : ℕ → Y) : ¬ @IsEmbedding ℕ Y .cofinite _ f := by
  letI : TopologicalSpace ℕ := .cofinite
  exact fun embedding => p067_l26 ℕ embedding.t2Space
abbrev NotEverySpaceEmbedsInT4 := @problem_8_1_1_note

theorem problem_8_1_5 : IsEmbedding (Subtype.val : RationalCopy → ℝ) ∧
    ∀ f : OnePoint RationalCopy → OnePoint ℝ, ¬ IsEmbedding f :=
  ⟨.subtypeVal,fun _ embedding => problem_8_1_205.2.2 embedding.t2Space⟩
abbrev OnePointConstructionDoesNotPreserveSubspaces := problem_8_1_5

theorem problem_8_1_101 :
    let K := (⊥ : TopologicalSpace (OnePoint ℕ))
    ¬ @CompactSpace _ K ∧ @IsEmbedding ℕ (OnePoint ℕ) _ K OnePoint.some ∧
      ¬ Tendsto (id : OnePoint ℕ → OnePoint ℕ) (𝓝 ∞) (@nhds _ K ∞) := by
  refine ⟨?_,?_,?_⟩
  · letI : TopologicalSpace (OnePoint ℕ) := ⊥
    haveI : DiscreteTopology (OnePoint ℕ) := ⟨rfl⟩
    intro compact
    exact (Set.infinite_univ (α := OnePoint ℕ)) isCompact_univ.finite_of_discrete
  · letI : TopologicalSpace (OnePoint ℕ) := ⊥
    refine ⟨⟨TopologicalSpace.ext_iff.2 fun S => ?_⟩,coe_injective⟩
    exact ⟨fun _ => ⟨OnePoint.some '' S,trivial,preimage_image_eq _ coe_injective⟩,
      fun _ => isOpen_discrete _⟩
  · intro cont
    rw [tendsto_id'] at cont
    have near : ({∞} : Set (OnePoint ℕ)) ∈ 𝓝 ∞ :=
      cont (@IsOpen.mem_nhds (OnePoint ℕ) ⊥ ∞ {∞} trivial rfl)
    obtain ⟨_,same,n,rfl⟩ := mem_closure_iff_nhds.mp (denseRange_coe (∞ : OnePoint ℕ)) _ near
    exact coe_ne_infty n same
abbrev DiscretizingInfinityBreaksCompactTargetLemma := problem_8_1_101

theorem problem_8_1_102 [CompactSpace X] [T2Space X] [Infinite X] :
    @T1Space X .cofinite ∧ ∃ x : X, @ContinuousOn X X _ .cofinite id {x}ᶜ ∧
      ¬ Tendsto (id : X → X) (@nhds X .cofinite x) (𝓝 x) := by
  obtain ⟨one,back,_,_⟩ := problem_5_4_105_a (X := X)
  refine ⟨one,?_⟩
  by_contra! noFailure
  have cont : Continuous[.cofinite,inferInstance] (id : X → X) :=
    (@continuous_iff_continuousAt X X .cofinite inferInstance id).mpr fun x =>
      noFailure x (@Continuous.continuousOn X X inferInstance .cofinite id {x}ᶜ back)
  exact p067_l26 X (t2Space_antitone (continuous_id_iff_le.mp cont) (inferInstance : T2Space X))
abbrev ClosedPointsCannotReplaceHausdorffness := @problem_8_1_102

theorem problem_8_1_103 :
    @RegularSpace Bool ⊤ ∧ @ContinuousOn Bool Bool _ ⊤ id ({true}ᶜ : Set Bool) ∧
      ¬ Tendsto (id : Bool → Bool) (@nhds Bool ⊤ true) (𝓝 true) := by
  refine ⟨p068_l33 _,@Continuous.continuousOn Bool Bool inferInstance ⊤ id {true}ᶜ
    (continuous_id_of_le le_top),fun cont => ?_⟩
  have near : ({true} : Set Bool) ∈ @nhds Bool ⊤ true :=
    cont ((isOpen_discrete _).mem_nhds rfl)
  obtain ⟨U,inside,opened,hit⟩ := (@mem_nhds_iff Bool ⊤ _ _).mp near
  have whole := ((isOpen_top_iff U).mp opened).resolve_left (nonempty_iff_ne_empty.mp ⟨_,hit⟩)
  exact Bool.false_ne_true (inside (show false ∈ U by rw [whole]; trivial))
abbrev RegularIndiscreteCounterexample := problem_8_1_103

def cofiniteExtension (X : Type*) [TopologicalSpace X] :=
  specialPoint X (· ∈ (cofinite : Filter X)) univ_mem (fun _ _ => inter_mem)
    (fun _ _ inside near => mem_of_superset near inside)

theorem cofiniteExtensionFacts [T1Space X] [Infinite X] :
    @T1Space (Option X) (cofiniteExtension X) ∧
    @CompactSpace (Option X) (cofiniteExtension X) ∧
    @IsEmbedding X (Option X) _ (cofiniteExtension X) some ∧
    @DenseRange (Option X) (cofiniteExtension X) X some := by
  letI := cofiniteExtension X
  refine ⟨⟨?_⟩,?_,specialEmbedding _ _ _ _,?_⟩
  · rintro (_ | x)
    · have trace : some ⁻¹' ({none} : Set (Option X)) = ∅ := by ext y; simp
      exact isOpen_compl_iff.mp ⟨by simp [trace],by simp⟩
    · have trace : some ⁻¹' ({some x} : Set (Option X)) = {x} := by ext y; simp
      exact isOpen_compl_iff.mp ⟨by simp [trace],fun _ => by
        change (some ⁻¹' ({some x}ᶜ : Set (Option X)))ᶜ.Finite
        simp [trace]⟩
  · apply isCompact_univ_iff.mp
    apply isCompact_of_finite_subcover
    intro ι U opened cover
    obtain ⟨i,hit⟩ := mem_iUnion.mp (cover (mem_univ none))
    have small : (some ⁻¹' U i)ᶜ.Finite := (opened i).2 hit
    obtain ⟨J,covered⟩ := (small.image some).isCompact.elim_finite_subcover U opened
      ((subset_univ _).trans cover)
    classical
    refine ⟨insert i J,?_⟩
    intro y _
    by_cases member : y ∈ U i
    · exact mem_iUnion₂.mpr ⟨i,Finset.mem_insert_self _ _,member⟩
    cases y with
    | none => exact (member hit).elim
    | some x =>
      obtain ⟨j,selected,inside⟩ := mem_iUnion₂.mp (covered ⟨x,member,rfl⟩)
      exact mem_iUnion₂.mpr ⟨j,Finset.mem_insert_of_mem selected,inside⟩
  · rintro (_ | x)
    · apply mem_closure_iff.mpr
      intro U opened hit
      obtain ⟨x,member⟩ := Filter.nonempty_of_mem (show some ⁻¹' U ∈ Filter.cofinite from opened.2 hit)
      exact ⟨some x,member,mem_range_self x⟩
    · exact subset_closure (mem_range_self x)

theorem problem_8_1_104 [T1Space X] [Infinite X] [CompactSpace X] :
    letI : TopologicalSpace (Option X) := cofiniteExtension X
    T1Space (Option X) ∧ CompactSpace (OnePoint X) ∧
      ∃ f : Option X ≃ OnePoint X, f none = ∞ ∧
        IsEmbedding (({∞}ᶜ : Set (OnePoint X)).restrict f.symm) ∧ ¬ ContinuousAt f none := by
  obtain ⟨one,_,embedding,dense⟩ := cofiniteExtensionFacts (X := X)
  letI : TopologicalSpace (Option X) := cofiniteExtension X
  let f : Option X ≃ OnePoint X := Equiv.refl (Option X)
  refine ⟨one,inferInstance,f,rfl,?_,?_⟩
  · rw [compl_infty]
    let copy := (isOpenEmbedding_coe (X := X)).isEmbedding.toHomeomorph
    have agreement : (range ((↑) : X → OnePoint X)).restrict f.symm =
        Option.some ∘ copy.symm := by
      funext point
      obtain ⟨x,rfl⟩ := copy.surjective point
      rw [Function.comp_apply,copy.symm_apply_apply]
      rfl
    rw [agreement]
    exact embedding.comp copy.symm.isEmbedding
  · intro continuous
    have isolated := (theorem_8_1_1 (X := X)).2.2.1 inferInstance
    have near : f ⁻¹' {∞} ∈ 𝓝 (none : Option X) := continuous (isolated.mem_nhds rfl)
    obtain ⟨_,hit,x,rfl⟩ := mem_closure_iff_nhds.mp (dense none) _ near
    exact coe_ne_infty x hit
abbrev IdenticalPuncturesDifferentPointNeighborhoods := @problem_8_1_104

theorem problem_8_1_107 [T1Space X] [NoncompactSpace X] [Infinite X]
    {K : Set X} (closed : IsClosed K) (compact : IsCompact K) (large : K.Infinite) :
    T1Space (OnePoint X) ∧ CompactSpace (OnePoint X) ∧ DenseRange ((↑) : X → OnePoint X) ∧
    IsEmbedding ((↑) : X → OnePoint X) ∧ @T1Space (Option X) (cofiniteExtension X) ∧
    @CompactSpace (Option X) (cofiniteExtension X) ∧
    @IsEmbedding X (Option X) _ (cofiniteExtension X) some ∧
    @DenseRange (Option X) (cofiniteExtension X) X some ∧
    IsOpen (outside K) ∧ ¬ IsOpen[cofiniteExtension X] (some '' K)ᶜ := by
  obtain ⟨one,small,embedding,dense⟩ := cofiniteExtensionFacts (X := X)
  refine ⟨inferInstance,inferInstance,denseRange_coe,isOpenEmbedding_coe.isEmbedding,
    one,small,embedding,dense,isOpen_compl_image_coe.mpr ⟨closed,compact⟩,?_⟩
  intro opened
  have finite : (some ⁻¹' (some '' K)ᶜ)ᶜ.Finite := opened.2 (by simp)
  rw [preimage_compl,compl_compl,preimage_image_eq _ (Option.some_injective X)] at finite
  exact large finite
abbrev TwoTOneExtensionsWithDifferentInfinityOpens := @problem_8_1_107

theorem problem_8_1_107_example :
    IsOpen (outside (Icc (0 : ℝ) 1)) ∧
      ¬ IsOpen[cofiniteExtension ℝ] (some '' Icc (0 : ℝ) 1)ᶜ :=
  (problem_8_1_107 isClosed_Icc isCompact_Icc (Icc_infinite zero_lt_one)).2.2.2.2.2.2.2.2
abbrev RealLineSeparatesTwoDenseTOneExtensions := problem_8_1_107_example

theorem problem_8_1_107_hint [CompactSpace X] :
    ¬ DenseRange ((↑) : X → OnePoint X) := by
  intro dense
  obtain ⟨_,hit,x,rfl⟩ := mem_closure_iff.mp (dense ∞) _
    (theorem_8_1_1.2.2.1 inferInstance) rfl
  exact coe_ne_infty x hit
abbrev CompactSourceCannotBeDenseInAddedPointModel := @problem_8_1_107_hint

end Wilansky.TopologyForAnalysis.Chapter08
