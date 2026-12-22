import Wilansky.TopologyForAnalysis.Chapter03.Sequences

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter03
open Set Filter Topology Chapter02
variable {X Y : Type*}

def definition_3_2_1 (family : Set (Set X)) :=
  univ ∈ family ∧ ∅ ∉ family ∧
    (∀ A ∈ family, ∀ B ∈ family, A ∩ B ∈ family) ∧
    ∀ A ∈ family, ∀ B, A ⊆ B → B ∈ family
abbrev IsProperFilter := @definition_3_2_1

theorem p051_l38 (family : Set (Set X)) :
    IsProperFilter family ↔ ∃ F : Filter X, F.NeBot ∧ family = F.sets := by
  constructor
  · rintro ⟨whole,noEmpty,inter,up⟩
    let F : Filter X := {
      sets := family
      univ_sets := whole
      sets_of_superset := fun member larger => up _ member _ larger
      inter_sets := fun left right => inter _ left _ right }
    exact ⟨F,⟨fun bottom => noEmpty (empty_mem_iff_bot.2 bottom)⟩,rfl⟩
  · rintro ⟨F,proper,rfl⟩
    exact ⟨univ_mem,empty_notMem F,fun _ first _ second => inter_mem first second,
      fun _ member _ larger => mem_of_superset member larger⟩
abbrev ProperFilterBridge := @p051_l38

theorem p051_l47 {family : Set (Set X)} (proper : IsProperFilter family) : family.Nonempty :=
  ⟨_,proper.1⟩
abbrev FilterFamilyNonempty := @p051_l47

abbrev example_3_2_1_a (x : X) : Filter X := pure x
abbrev DiscreteFilter := @example_3_2_1_a

abbrev example_3_2_1_b (_x : X) : Filter X := ⊤
abbrev IndiscreteFilter := @example_3_2_1_b

theorem p052_l03 (x y : X) : IndiscreteFilter x = IndiscreteFilter y ∧
    IsProperFilter (IndiscreteFilter x).sets ∧ IsProperFilter (DiscreteFilter x).sets := by
  letI : Nonempty X := ⟨x⟩
  exact ⟨rfl,(p051_l38 _).2 ⟨⊤,inferInstance,rfl⟩,(p051_l38 _).2 ⟨pure x,inferInstance,rfl⟩⟩
abbrev PointFilterLaws := @p052_l03

theorem example_3_2_2_a (x : X) : @nhds X ⊥ x = pure x := by
  letI : TopologicalSpace X := ⊥
  apply le_antisymm _ (pure_le_nhds x)
  exact le_pure_iff.mpr ((show IsOpen[⊥] ({x} : Set X) from trivial).mem_nhds rfl)
abbrev DiscreteNeighborhoodFilter := @example_3_2_2_a

theorem example_3_2_2_b (x : X) : @nhds X ⊤ x = ⊤ := nhds_top
abbrev IndiscreteNeighborhoodFilter := @example_3_2_2_b

theorem example_3_2_2_c [TopologicalSpace X] (x : X) : IsProperFilter (𝓝 x).sets :=
  (p051_l38 _).2 ⟨𝓝 x,inferInstance,rfl⟩
abbrev NeighborhoodsFormProperFilter := @example_3_2_2_c

abbrev p052_l12 [TopologicalSpace X] (F : Filter X) [F.NeBot] (x : X) := F ≤ 𝓝 x
abbrev FilterLimit := @p052_l12

def p052_l16 [TopologicalSpace X] (F : Filter X) [F.NeBot] (x : X) :=
  F ≤ 𝓝 x ∧ ∀ y, F ≤ 𝓝 y → y = x
abbrev UniqueFilterLimit := @p052_l16

theorem p052_l19 [TopologicalSpace X] {F G : Filter X} [F.NeBot] [G.NeBot] {x : X}
    (limit : F ≤ 𝓝 x) (extension : F.sets ⊆ G.sets) : G ≤ 𝓝 x :=
  (show G ≤ F from fun _ h => extension h).trans limit
abbrev ExtensionsPreserveLimits := @p052_l19

theorem example_3_2_3 [TopologicalSpace X] (x : X) : FilterLimit (𝓝 x) x := le_rfl
abbrev NeighborhoodsConverge := @example_3_2_3

abbrev example_3_2_4_a (u : Sequence X) := map u atTop
abbrev SequenceFilter := @example_3_2_4_a

theorem problem_3_2_1 (u : Sequence X) :
    IsProperFilter {A : Set X | ∀ᶠ n in atTop, u n ∈ A} :=
  (p051_l38 _).2 ⟨map u atTop,inferInstance,rfl⟩
abbrev SequenceEventualityProper := @problem_3_2_1

theorem example_3_2_4_b [TopologicalSpace X] (u : Sequence X) (x : X) :
    Tendsto u atTop (𝓝 x) ↔ SequenceFilter u ≤ 𝓝 x := Iff.rfl
abbrev SequenceFilterCriterion := @example_3_2_4_b

structure definition_3_2_2 (B : Set (Set X)) : Prop where
  inhabited : B.Nonempty
  nonempty : ∀ A ∈ B, A.Nonempty
  refines : ∀ A ∈ B, ∀ C ∈ B, ∃ E ∈ B, E ⊆ A ∩ C
abbrev IsFilterBase := @definition_3_2_2

variable {B : Set (Set X)}

theorem p052_l50 (F : Filter X) [F.NeBot] : IsFilterBase F.sets :=
  ⟨⟨_,univ_mem⟩,fun _ member => nonempty_of_mem member,
    fun _ left _ right => ⟨_,inter_mem left right,Subset.rfl⟩⟩
abbrev FilterIsBase := @p052_l50

def p052_l52 (base : IsFilterBase B) : Filter X where
  sets := {U | ∃ A ∈ B, A ⊆ U}
  univ_sets := base.inhabited.imp fun _ member => ⟨member,subset_univ _⟩
  sets_of_superset := by
    rintro _ _ ⟨A,member,inside⟩ larger
    exact ⟨A,member,inside.trans larger⟩
  inter_sets := by
    rintro _ _ ⟨A,left,first⟩ ⟨C,right,second⟩
    obtain ⟨E,member,inside⟩ := base.refines A left C right
    exact ⟨E,member,inside.trans (inter_subset_inter first second)⟩
abbrev BaseFilter := @p052_l52

theorem problem_3_2_2 (base : IsFilterBase B) :
    IsProperFilter {U | ∃ A ∈ B, A ⊆ U} := by
  refine (p051_l38 _).2 ⟨BaseFilter base,forall_mem_nonempty_iff_neBot.1 ?_,rfl⟩
  rintro _ ⟨A,member,inside⟩
  exact (base.nonempty A member).mono inside
abbrev BaseGeneratesProperFilter := @problem_3_2_2

theorem baseProper (base : IsFilterBase B) : (BaseFilter base).NeBot := by
  apply forall_mem_nonempty_iff_neBot.1
  rintro _ ⟨A,member,inside⟩
  exact (base.nonempty A member).mono inside

def p052_l53 [TopologicalSpace X] (base : IsFilterBase B) (x : X) := BaseFilter base ≤ 𝓝 x
abbrev BaseLimit := @p052_l53

theorem p052_l55 [TopologicalSpace X] (base : IsFilterBase B) (x : X) :
    BaseLimit base x ↔ ∀ N ∈ 𝓝 x, ∃ A ∈ B, A ⊆ N := Filter.le_def
abbrev BaseNeighborhoodCriterion := @p052_l55

theorem problem_3_2_3_a {F : Filter X} [F.NeBot] {A C : Set X} (left : A ∈ F) (right : C ∈ F) :
    (A ∩ C).Nonempty := nonempty_of_mem (inter_mem left right)
abbrev FilterMembersMeet := @problem_3_2_3_a

theorem problem_3_2_3_b (base : IsFilterBase B) {A C : Set X} (left : A ∈ B) (right : C ∈ B) :
    (A ∩ C).Nonempty := by
  obtain ⟨E,member,inside⟩ := base.refines A left C right
  exact (base.nonempty E member).mono inside
abbrev BaseMembersMeet := @problem_3_2_3_b

theorem problem_3_2_4 {F : Filter X} [F.NeBot] (finite : B.Finite) (inside : B ⊆ F.sets) :
    ⋂₀ B ∈ F := by
  induction B,finite using Set.Finite.induction_on with
  | empty => simp
  | @insert A C _ _ previous =>
    rw [sInter_insert]
    exact inter_mem (inside (mem_insert _ _)) (previous (fun _ h => inside (Or.inr h)))
abbrev FiniteFilterIntersections := @problem_3_2_4

abbrev DirectImages (f : X → Y) (B : Set (Set X)) := Set.image f '' B

theorem problem_3_2_5_a (f : X → Y) (base : IsFilterBase B) : IsFilterBase (DirectImages f B) := by
  refine ⟨base.inhabited.image _,?_,?_⟩
  · rintro _ ⟨A,member,rfl⟩; exact (base.nonempty A member).image _
  · rintro _ ⟨A,left,rfl⟩ _ ⟨C,right,rfl⟩
    obtain ⟨E,member,inside⟩ := base.refines A left C right
    exact ⟨_,⟨E,member,rfl⟩,(image_mono inside).trans (image_inter_subset _ _ _)⟩
abbrev DirectImagesFormBase := @problem_3_2_5_a

theorem imageBaseFilter (f : X → Y) (base : IsFilterBase B) :
    BaseFilter (problem_3_2_5_a f base) = map f (BaseFilter base) := by
  ext U
  constructor
  · rintro ⟨_,⟨A,member,rfl⟩,inside⟩; exact ⟨A,member,image_subset_iff.mp inside⟩
  · rintro ⟨A,member,inside⟩; exact ⟨_,⟨A,member,rfl⟩,image_subset_iff.mpr inside⟩

theorem originalBase (F : Filter X) [F.NeBot] : BaseFilter (p052_l50 F) = F := by
  ext A
  exact ⟨fun ⟨_,member,larger⟩ => mem_of_superset member larger,fun h => ⟨A,h,Subset.rfl⟩⟩

theorem problem_3_2_5_b (f : X → Y) (F : Filter X) [F.NeBot] :
    IsProperFilter (DirectImages f F.sets) ↔ Function.Surjective f := by
  constructor
  · intro proper y
    obtain ⟨A,_,full⟩ := proper.1
    obtain ⟨x,_,maps⟩ := (show y ∈ f '' A by rw [full]; trivial)
    exact ⟨x,maps⟩
  · intro onto
    refine (p051_l38 _).2 ⟨map f F,inferInstance,?_⟩
    ext U
    constructor
    · rintro ⟨A,member,rfl⟩
      exact mem_map.mpr (mem_of_superset (show A ∈ F from member)
        (subset_preimage_image f A))
    · intro member; exact ⟨f ⁻¹' U,member,image_preimage_eq U onto⟩
abbrev DirectFilterImagesRequireOnto := @problem_3_2_5_b

theorem example_3_2_5_a {S : Set X} (proper : S ≠ univ) (F : Filter S) [F.NeBot] :
    ¬ IsProperFilter (DirectImages Subtype.val F.sets) ∧ IsFilterBase (DirectImages Subtype.val F.sets) := by
  refine ⟨fun filter => proper (eq_univ_of_forall fun x => ?_),problem_3_2_5_a _ (p052_l50 F)⟩
  obtain ⟨y,rfl⟩ := (problem_3_2_5_b _ F).1 filter x
  exact y.property
abbrev ProperSubspaceFilterOnlyBase := @example_3_2_5_a

theorem example_3_2_5_b {S : Set X} {family : Set (Set S)} (base : IsFilterBase family) :
    IsFilterBase (DirectImages Subtype.val family) := problem_3_2_5_a _ base
abbrev SubspaceBasesLift := @example_3_2_5_b

theorem problem_3_2_6 (F : Filter X) [F.NeBot] (x : X) : F = pure x ↔ {x} ∈ F := by
  refine ⟨fun equal => equal.symm ▸ singleton_mem_pure,fun single => le_antisymm (le_pure_iff.2 single) ?_⟩
  intro U member
  obtain ⟨y,hy,inside⟩ := problem_3_2_3_a single member
  exact mem_pure.2 ((mem_singleton_iff.mp hy) ▸ inside)
abbrev SingletonCharacterizesPointFilter := @problem_3_2_6

theorem example_3_2_6_a [TopologicalSpace X] (x : X) : (pure x : Filter X) ≤ 𝓝 x := pure_le_nhds x
abbrev PointFilterConverges := @example_3_2_6_a

theorem singleBase {A : Set X} (inhabited : A.Nonempty) : IsFilterBase {A} := by
  refine ⟨⟨A,rfl⟩,?_,?_⟩
  · rintro _ rfl; exact inhabited
  · rintro _ rfl _ rfl; exact ⟨_,rfl,subset_inter Subset.rfl Subset.rfl⟩

theorem example_3_2_6_b (x : X) :
    BaseFilter (singleBase (singleton_nonempty x)) = pure x := by
  ext U
  constructor
  · rintro ⟨_,rfl,inside⟩; exact inside rfl
  · intro member; exact ⟨_,rfl,singleton_subset_iff.mpr member⟩
abbrev SingletonGeneratesPointFilter := @example_3_2_6_b

end Wilansky.TopologyForAnalysis.Chapter03
