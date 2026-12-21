import Copson.MetricSpaces.Chapter01.Mappings
import Mathlib.Logic.Equiv.Set

noncomputable section
open Set Function
namespace Copson.MetricSpaces.Chapter07

variable {X Y Z : Type*} {f : X → Y} {A B : Set X} {U V : Set Y}

abbrev p090_l08 (X Y : Type*) [Nonempty X] [Nonempty Y] := X → Y
abbrev Mapping := p090_l08

abbrev p090_l13 (f : X → Y) := range f
abbrev MappingRange := @p090_l13

theorem p090_l15 [Nonempty X] (y : Y) : range f = {y} ↔ f = const X y := by
  constructor
  · intro singleton
    exact funext fun x => mem_singleton_iff.mp (show f x ∈ ({y} : Set Y) by
      rw [← singleton]; exact mem_range_self x)
  · rintro rfl
    exact range_const
abbrev ConstantExactlyWhenSingletonRange := @p090_l15

theorem p090_l15_b : range (const Unit false) ⊂ (univ : Set Bool) :=
  ⟨subset_univ _, fun cover => by simpa [Function.const] using cover (mem_univ true)⟩
abbrev ConstantCanMissValues := p090_l15_b

abbrev p090_l21 := @Chapter01.p023_l21
abbrev SingleValuedGraph := @p090_l21

theorem p090_l27 (f : X → Y) (x : X) : ∃ y, (x, y) ∈ graphOn f univ :=
  ⟨f x, by simp⟩
abbrev GraphHasEveryInput := @p090_l27

theorem p090_l28 {x x' : X} {y y' : Y} (first : (x, y) ∈ graphOn f univ)
    (second : (x', y') ∈ graphOn f univ) (different : y ≠ y') : x ≠ x' := by
  rintro rfl
  exact different ((mem_graphOn.mp first).2.symm.trans (mem_graphOn.mp second).2)
abbrev DifferentOutputsRequireDifferentInputs := @p090_l28

theorem p090_l29 : Surjective f ↔ range f = univ := range_eq_univ.symm
abbrev OntoIffFullRange := @p090_l29

abbrev p090_l34 (f : X → Y) (A : Set X) := f '' A
abbrev DirectImage := @p090_l34

abbrev p091_l02 (f : X → Y) (U : Set Y) := f ⁻¹' U
abbrev InverseImage := @p091_l02

theorem p091_l05 (missed : ∀ x, f x ∉ U) : f ⁻¹' U = ∅ :=
  eq_empty_of_forall_notMem missed
abbrev MissedSetHasEmptyPreimage := @p091_l05

theorem p091_l06 :
    (const Bool false ⁻¹' {true} = ∅) ∧ (id ⁻¹' {true} = ({true} : Set Bool)) ∧
    (const Bool false ⁻¹' {false} = univ) ∧ ¬ (∀ y, ∃! x : Bool, const Bool false x = y) := by
  refine ⟨by ext; simp [Function.const], rfl, by ext; simp [Function.const], fun inverse => ?_⟩
  obtain ⟨x, impossible, _⟩ := inverse true
  cases impossible
abbrev EmptySingleAndMultipleFibers := p091_l06

theorem p091_l10 : Injective f ↔ ∀ y, (f ⁻¹' {y}).Subsingleton := by
  constructor
  · intro one y x first z second
    exact one ((show f x = y from first).trans (show f z = y from second).symm)
  · intro small x z same
    exact small (f z) same rfl
abbrev InjectionByFibers := @p091_l10

theorem p091_l13 (one : Injective f) {x z : X} (different : x ≠ z) : f x ≠ f z :=
  one.ne different
abbrev InjectiveSeparatesPoints := @p091_l13

theorem p091_l14 (one : Injective f) :
    ∃ inverse : range f → X, Surjective inverse ∧ ∀ y, f (inverse y) = y.val :=
  ⟨(Equiv.ofInjective f one).symm, (Equiv.ofInjective f one).symm.surjective,
    fun y => congrArg Subtype.val ((Equiv.ofInjective f one).apply_symm_apply y)⟩
abbrev InverseFromRangeOntoDomain := @p091_l14

theorem p091_l15 : Bijective f ↔ ∀ y, ∃! x, f x = y := bijective_iff_existsUnique f
abbrev BijectionByUniquePreimages := @p091_l15

theorem p091_l18 {D : Set ℂ} {analytic : ℂ → ℂ} (_regular : AnalyticOnNhd ℂ analytic D)
    (univalent : InjOn analytic D) :
    Bijective (fun z : D => (⟨analytic z, z, z.property, rfl⟩ : analytic '' D)) := by
  constructor
  · intro x y same
    exact Subtype.ext (univalent x.property y.property (congrArg Subtype.val same))
  · rintro ⟨_, x, inDomain, rfl⟩
    exact ⟨⟨x, inDomain⟩, rfl⟩
abbrev UnivalentBijectionOntoImage := @p091_l18

abbrev p091_l20 (g : Y → Z) (f : X → Y) := g ∘ f
abbrev ComposeMappings := @p091_l20

theorem property_57_i (proper : A ⊂ B) : f '' A ⊆ f '' B := image_mono proper.1
abbrev ImageMonotoneForProperSubsets := @property_57_i

theorem property_57_ii : f '' (A ∪ B) = f '' A ∪ f '' B := image_union _ _ _
abbrev ImageOfUnion := @property_57_ii

theorem property_57_iii : f '' (A ∩ B) ⊆ f '' A ∩ f '' B :=
  subset_inter (image_mono inter_subset_left) (image_mono inter_subset_right)
abbrev ImageOfIntersectionInclusion := @property_57_iii

theorem property_57_iv : f ⁻¹' (U ∪ V) = f ⁻¹' U ∪ f ⁻¹' V := rfl
abbrev PreimageOfUnion := @property_57_iv

theorem property_57_v : f ⁻¹' (U ∩ V) = f ⁻¹' U ∩ f ⁻¹' V := rfl
abbrev PreimageOfIntersection := @property_57_v

theorem property_57_vi : f ⁻¹' Uᶜ = (f ⁻¹' U)ᶜ := rfl
abbrev PreimageOfComplement := @property_57_vi

theorem property_57_vii (given : U = f '' A) : A ⊆ f ⁻¹' U :=
  given.symm ▸ subset_preimage_image f A
abbrev PreimageContainsOriginal := @property_57_vii

theorem property_57_viii (given : A = f ⁻¹' U) : f '' A ⊆ U :=
  given.symm ▸ image_preimage_subset f U
abbrev ImageInsideOriginal := @property_57_viii

theorem property_57_ix : (∀ A B : Set X, A ⊂ B → f '' A ⊂ f '' B) ↔ Injective f := by
  constructor
  · intro strict x y same
    by_contra distinct
    have proper : ({y} : Set X) ⊂ {x, y} :=
      ⟨by simp, fun reverse => distinct (reverse (by simp : x ∈ ({x, y} : Set X)))⟩
    exact (strict _ _ proper).2 (by simp [same])
  · intro one A B proper
    exact ⟨image_mono proper.1, fun reverse => proper.2 (by
      simpa only [one.preimage_image] using preimage_mono (f := f) reverse)⟩
abbrev StrictImageMonotonicityIffInjection := @property_57_ix

theorem property_57_x : (∀ A B : Set X, f '' (A ∩ B) = f '' A ∩ f '' B) ↔ Injective f := by
  constructor
  · intro distributes x y same
    have common : f x ∈ f '' ({x} ∩ {y}) := by
      rw [distributes]
      exact ⟨⟨x, rfl, rfl⟩, ⟨y, rfl, same.symm⟩⟩
    obtain ⟨z, ⟨left, right⟩, _⟩ := common
    exact (show z = x from left).symm.trans right
  · exact fun one _ _ => image_inter one
abbrev IntersectionPreservationIffInjection := @property_57_x

theorem property_57_xi : (∀ A : Set X, f ⁻¹' (f '' A) = A) ↔ Injective f := by
  constructor
  · intro exactFibers x y same
    have member : x ∈ f ⁻¹' (f '' {y}) := ⟨y, rfl, same.symm⟩
    rw [exactFibers] at member
    exact member
  · exact fun one => one.preimage_image
abbrev ExactPreimageOfImagesIffInjection := @property_57_xi

theorem property_57_xii : (∀ U : Set Y, f '' (f ⁻¹' U) = U) ↔ Surjective f := by
  constructor
  · intro exactImages y
    obtain ⟨x, _, value⟩ := (show y ∈ f '' (f ⁻¹' univ) by rw [exactImages]; trivial)
    exact ⟨x, value⟩
  · exact fun onto => onto.image_preimage
abbrev ExactImageOfPreimagesIffSurjection := @property_57_xii

end Copson.MetricSpaces.Chapter07
