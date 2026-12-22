import Wilansky.TopologyForAnalysis.Chapter03.Filters

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter03
open Set Filter Topology Chapter02
variable {X Y : Type*} {B : Set (Set X)}

section
variable [TopologicalSpace X] {x : X} {S : Set X}

theorem p053_l28 (adherent : x ∈ closure S) :
    IsFilterBase ((fun N => N ∩ S) '' (𝓝 x).sets) := by
  refine ⟨⟨_,univ,univ_mem,rfl⟩,?_,?_⟩
  · rintro _ ⟨N,near,rfl⟩
    exact mem_closure_iff_nhds.1 adherent N near
  · rintro _ ⟨U,left,rfl⟩ _ ⟨V,right,rfl⟩
    exact ⟨_,⟨U ∩ V,inter_mem left right,rfl⟩,fun y h => ⟨⟨h.1.1,h.2⟩,h.1.2,h.2⟩⟩
abbrev NeighborhoodTraceBase := @p053_l28

theorem theorem_3_2_1 : x ∈ closure S ↔
    ∃ (B : Set (Set X)) (base : IsFilterBase B), (∀ A ∈ B, A ⊆ S) ∧ BaseLimit base x := by
  constructor
  · intro adherent
    refine ⟨_,p053_l28 adherent,?_,?_⟩
    · rintro _ ⟨_,_,rfl⟩; exact inter_subset_right
    · intro N near; exact ⟨_,⟨N,near,rfl⟩,inter_subset_left⟩
  · rintro ⟨B,base,inside,limit⟩
    apply mem_closure_iff_nhds.2
    intro N near
    obtain ⟨A,member,smaller⟩ := (p052_l55 base x).1 limit N near
    exact (base.nonempty A member).mono (subset_inter smaller (inside A member))
abbrev ClosureByFilterBases := @theorem_3_2_1

theorem problem_3_2_16_b (localBase : LocalBase x B) : IsFilterBase B := by
  obtain ⟨A,member,_⟩ := localBase.2 univ univ_mem
  exact ⟨⟨A,member⟩,fun U h => nonempty_of_mem (localBase.1 U h),
    fun U left V right => localBase.2 _ (inter_mem (localBase.1 U left) (localBase.1 V right))⟩
abbrev LocalBaseIsFilterBase := @problem_3_2_16_b

theorem problem_3_2_101_a (base : IsFilterBase B) : IsFilterBase (closure '' B) := by
  refine ⟨base.inhabited.image _,?_,?_⟩
  · rintro _ ⟨A,member,rfl⟩; exact (base.nonempty A member).mono subset_closure
  · rintro _ ⟨A,left,rfl⟩ _ ⟨C,right,rfl⟩
    obtain ⟨E,member,inside⟩ := base.refines A left C right
    exact ⟨_,⟨E,member,rfl⟩,subset_inter (closure_mono (inside.trans inter_subset_left))
      (closure_mono (inside.trans inter_subset_right))⟩
abbrev ClosingBaseMembers := @problem_3_2_101_a

theorem problem_3_2_101_b (base : IsFilterBase B) :
    BaseFilter base ≤ BaseFilter (problem_3_2_101_a base) := by
  rintro _ ⟨_,⟨A,member,rfl⟩,inside⟩
  exact ⟨A,member,subset_closure.trans inside⟩
abbrev ClosureBaseGeneratesLess := @problem_3_2_101_b

theorem problem_3_2_107 (all : ∀ F : Filter X, F.NeBot → F ≤ 𝓝 x) : 𝓝 x = ⊤ := by
  letI : Nonempty X := ⟨x⟩
  exact top_unique (all ⊤ inferInstance)
abbrev UniversalFilterLimitTrivialNeighborhoods := @problem_3_2_107
end

theorem theorem_3_2_2_a (first second : TopologicalSpace X) :
    first ≤ second ↔ ∀ (F : Filter X), F.NeBot → ∀ x, F ≤ @nhds X first x → F ≤ @nhds X second x := by
  refine ⟨fun finer _ _ _ limit => limit.trans (nhds_mono finer),fun preserves => ?_⟩
  letI := first
  exact (le_iff_nhds _ _).2 fun x => preserves (𝓝 x) inferInstance x le_rfl
abbrev RefinementByFilterLimits := @theorem_3_2_2_a

theorem theorem_3_2_2_b (first second : TopologicalSpace X) :
    first = second ↔ ∀ (F : Filter X), F.NeBot → ∀ x, F ≤ @nhds X first x ↔ F ≤ @nhds X second x :=
  ⟨by rintro rfl _ _ _; rfl,fun same => le_antisymm
    ((theorem_3_2_2_a _ _).2 fun F proper x => (same F proper x).1)
    ((theorem_3_2_2_a _ _).2 fun F proper x => (same F proper x).2)⟩
abbrev EqualityByFilterLimits := @theorem_3_2_2_b

theorem problem_3_2_104 (f : X → Y) (x : X) :
    BaseFilter (problem_3_2_5_a f (p052_l50 (pure x))) = pure (f x) := by
  rw [imageBaseFilter f (p052_l50 (pure x)), originalBase, map_pure]
abbrev PointFilterDirectImage := @problem_3_2_104

theorem problem_3_2_103 [TopologicalSpace Y] (f : X → Y) (x : X) :
    BaseLimit (problem_3_2_5_a f (p052_l50 (pure x))) (f x) := by
  change BaseFilter _ ≤ _
  rw [problem_3_2_104]
  exact pure_le_nhds _
abbrev ArbitraryMapPointLimit := @problem_3_2_103

abbrev p055_l31 (x : X) : Filter X := pure x ⊔ Filter.cofinite
abbrev FrechetAtPoint := @p055_l31

theorem problem_3_2_105_a (x : X) : IsProperFilter {A : Set X | x ∈ A ∧ Aᶜ.Finite} :=
  (p051_l38 _).2 ⟨FrechetAtPoint x,
    neBot_of_le (show pure x ≤ FrechetAtPoint x from le_sup_left),rfl⟩
abbrev FrechetAtPointProper := @problem_3_2_105_a

theorem problem_3_2_105_b [Finite X] (x : X) : FrechetAtPoint x = pure x := by
  ext A
  exact ⟨fun h => h.1,fun h => ⟨h,toFinite _⟩⟩
abbrev FiniteFrechetPointFilter := @problem_3_2_105_b

theorem problem_3_2_105_c (x : X) : FrechetAtPoint x = @nhds X .cofinite x := by
  letI : TopologicalSpace X := .cofinite
  ext U
  constructor
  · rintro ⟨inside,small⟩
    exact (show IsOpen U from fun _ => small).mem_nhds inside
  · intro near
    obtain ⟨A,included,opened,inside⟩ := mem_nhds_iff.1 near
    exact ⟨included inside,(opened ⟨x,inside⟩).subset (compl_subset_compl.mpr included)⟩
abbrev CofiniteNeighborhoods := @problem_3_2_105_c

abbrev p055_l34 (X : Type*) [Infinite X] := (Filter.cofinite : Filter X)
abbrev FrechetAtInfinity := p055_l34

theorem problem_3_2_106 (X : Type*) [Infinite X] : IsProperFilter {A : Set X | Aᶜ.Finite} :=
  (p051_l38 _).2 ⟨FrechetAtInfinity X,inferInstance,rfl⟩
abbrev FrechetAtInfinityProper := problem_3_2_106

def p055_l39_discrete (base : IsFilterBase B) := ∃ x, BaseFilter base = pure x
abbrev DiscreteBase := @p055_l39_discrete
def p055_l39_indiscrete (base : IsFilterBase B) := BaseFilter base = ⊤
abbrev IndiscreteBase := @p055_l39_indiscrete
def p055_l39_cofinite (base : IsFilterBase B) :=
  BaseFilter base = Filter.cofinite ∨ ∃ x, BaseFilter base = FrechetAtPoint x
abbrev CofiniteBase := @p055_l39_cofinite

theorem problem_3_2_108_a (x : X) : DiscreteBase (singleBase (singleton_nonempty x)) :=
  ⟨x,example_3_2_6_b x⟩
abbrev SingletonDiscreteBase := @problem_3_2_108_a

theorem problem_3_2_108_b :
    ∃ (B : Set (Set ℝ)) (base : IsFilterBase B), CofiniteBase base ∧ ¬ IsProperFilter B := by
  let B := {U : Set ℝ | Uᶜ.Finite ∧ U ≠ univ}
  have refineSet (U : Set ℝ) (small : Uᶜ.Finite) : ∃ A ∈ B, A ⊆ U := by
    refine ⟨U ∩ {0}ᶜ,⟨?_,fun full => ?_⟩,inter_subset_left⟩
    · rw [compl_inter,compl_compl]; exact small.union (finite_singleton _)
    · exact (show (0 : ℝ) ∈ U ∩ {0}ᶜ by rw [full]; trivial).2 rfl
  have base : IsFilterBase B := by
    obtain ⟨A,member,_⟩ := refineSet univ (by simp)
    refine ⟨⟨A,member⟩,fun U h => nonempty_of_mem (show U ∈ Filter.cofinite from h.1),?_⟩
    intro U left V right
    exact refineSet _ (by rw [compl_inter]; exact left.1.union right.1)
  refine ⟨B,base,Or.inl ?_,fun filter => filter.1.2 rfl⟩
  ext U
  exact ⟨fun ⟨_,member,inside⟩ => member.1.subset (compl_subset_compl.mpr inside),refineSet U⟩
abbrev ProperCofiniteSetsBaseOnly := problem_3_2_108_b

theorem problem_3_2_203 : ∃ t s : TopologicalSpace Bool, t ≠ s ∧
    ∀ F : Filter Bool, F.NeBot → ((∃ x, F ≤ @nhds Bool t x) ↔ ∃ x, F ≤ @nhds Bool s x) := by
  obtain ⟨t,opens,_⟩ := example_2_3_3 true false (by decide)
  have only : @nhds Bool t true = ⊤ := by
    letI := t
    apply top_unique
    intro N near
    obtain ⟨U,included,opened,member⟩ := mem_nhds_iff.1 near
    rcases (opens U).1 opened with rfl | rfl | rfl
    · contradiction
    · simp at member
    · exact mem_top.mpr (eq_univ_of_forall fun _ => included trivial)
  refine ⟨t,⊤,fun equal => ?_,fun F _ => iff_of_true ⟨true,by rw [only]; exact le_top⟩
    ⟨true,by rw [nhds_top]; exact le_top⟩⟩
  have opened := (opens {false}).2 (Or.inr (Or.inl rfl))
  rw [equal] at opened
  letI : TopologicalSpace Bool := ⊤
  have near := opened.mem_nhds (show false ∈ ({false} : Set Bool) from rfl)
  rw [nhds_top] at near
  exact Bool.noConfusion (show true = false from mem_top_iff_forall.mp near true)
abbrev ConvergenceWithoutNamedLimits := problem_3_2_203

end Wilansky.TopologyForAnalysis.Chapter03
