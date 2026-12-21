import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Balanced
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Topology.Category.CompHaus.Basic
import Mathlib.Topology.Category.UniformSpace

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter14
open CategoryTheory
universe u v w
variable {A : Type u} [Category.{v} A] {X Y Z W : A}

abbrev p328_l26 := Category
abbrev CategoryLaws := p328_l26 -- 328:26-329:20 | Objects and typed arrows with identities and composition. | CategoryTheory.Category

def p328_l39 (A : Type u) [Category.{v} A] := Σ X Y : A, X ⟶ Y
abbrev TaggedArrow := p328_l39 -- 328:36-42 | Package source and target with each arrow.
theorem example_14_3_1 {T : Type u} {S U : Set T} (proper : S ⊂ U) :
    (⟨S,S,𝟙 (↥S)⟩ : TaggedArrow (Type u)).1 = ↥S ∧
    (⟨S,S,𝟙 (↥S)⟩ : Σ A B : Set T, ↥A ⟶ ↥B) ≠
      ⟨S,U,TypeCat.ofHom (Set.inclusion proper.le)⟩ := by
  exact ⟨rfl,fun same => proper.ne (congrArg (fun arrow => arrow.2.1) same)⟩
abbrev IdentityAndInclusionTags := @example_14_3_1 -- 328:43-54 | The same point rule has distinct arrows when tagged by its two different codomains.

theorem equation_14_3_1 (f : X ⟶ Y) : 𝟙 X ≫ f = f ∧ f ≫ 𝟙 Y = f :=
  ⟨Category.id_comp f,Category.comp_id f⟩
abbrev TwoIdentityLaws := @equation_14_3_1 -- 329:7-10 | Two unit equations. | CategoryTheory.Category.id_comp,CategoryTheory.Category.comp_id
theorem equation_14_3_2 (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) :
    (f ≫ g) ≫ h = f ≫ (g ≫ h) := Category.assoc f g h
abbrev AssociativeComposition := @equation_14_3_2 -- 329:12-15 | Associativity. | CategoryTheory.Category.assoc
theorem p329_l21 (e : X ⟶ X) (unit : ∀ f : X ⟶ X, e ≫ f = f) : e = 𝟙 X :=
  (Category.comp_id e).symm.trans (unit _)
abbrev UnitUnique := @p329_l21 -- 329:21-22 | Testing an alternative unit against the identity determines it.

abbrev example_14_3_2_sets := Type u
abbrev SetsCategory := example_14_3_2_sets -- 329:24-26 | The category of sets at a fixed universe. | TypeCat.ofHom
abbrev example_14_3_2_haus := ObjectProperty.FullSubcategory (fun X : TopCat => T2Space X)
abbrev HausdorffCategory := example_14_3_2_haus -- 329:26-28 | Full category on the Hausdorff spaces. | CategoryTheory.ObjectProperty.FullSubcategory
abbrev p332_l24 :=
  ObjectProperty.ι (fun X : TopCat => T2Space X) ⋙ forget TopCat
abbrev ForgetHausdorffStructure := p332_l24 -- 332:24-29 | Forget topology and retain the underlying maps. | CategoryTheory.forget

abbrev p329_l32 := @Epi
abbrev EpicArrow := @p329_l32 -- 329:31-35 | Right cancellation in functional notation. | CategoryTheory.Epi
theorem p329_l34 {S T R : Type*} {f : S → T} (onto : Function.Surjective f)
    {g h : T → R} (equal : g ∘ f = h ∘ f) : g = h := onto.injective_comp_right equal
abbrev SurjectionsCancel := @p329_l34 -- 329:33-39 | Surjectivity implies right cancellation for any permitted tests.
abbrev example_14_3_4_category := CompHaus
abbrev CompactHausdorffCategory := example_14_3_4_category -- 329:46-48 | Compact Hausdorff spaces with continuous maps. | CompHaus
abbrev example_14_3_4 := @CompHaus.epi_iff_surjective
abbrev CompactHausdorffEpiCriterion := @example_14_3_4 -- 329:49-330:6 | Compact Hausdorff epimorphisms are surjective and conversely. | CompHaus.epi_iff_surjective
abbrev p330_l07 := @Mono
abbrev MonicArrow := @p330_l07 -- 330:7-12 | Left cancellation in functional notation. | CategoryTheory.Mono
theorem p330_l08 {S T R : Type*} {f : S → T} (one : Function.Injective f)
    {g h : R → S} (equal : f ∘ g = f ∘ h) : g = h := funext fun x => one (congrFun equal x)
abbrev InjectionsCancel := @p330_l08 -- 330:8-12 | Injections cancel on all permitted inputs.
abbrev p330_l14 (f : X ⟶ Y) := Mono f
abbrev SubobjectBy := @p330_l14 -- 330:14-16 | Subobject by a specified monomorphism. | CategoryTheory.Mono
abbrev p330_l17 (f : X ⟶ Y) := IsSplitEpi f
abbrev CategoricalRetraction := @p330_l17 -- 330:17-19 | Retraction in the categorical sense. | CategoryTheory.IsSplitEpi
def p330_l19 (Y X : A) := ∃ r : X ⟶ Y, IsSplitEpi r
abbrev CategoricalRetract := @p330_l19 -- 330:19 | Object exhibited by a split epimorphism.
theorem p330_l34 (retract : CategoricalRetract Y X) : ∃ i : Y ⟶ X, Mono i := by
  obtain ⟨r,split⟩ := retract
  exact ⟨section_ r,inferInstance⟩
abbrev RetractsAreSubobjects := @p330_l34 -- 330:34-37 | Any chosen section exhibits the retract as a subobject.
abbrev p330_l38 := @Projective
abbrev ProjectiveObject := @p330_l38 -- 330:38-56 | The lifting triangle commutes for the chosen factor. | CategoryTheory.Projective
theorem p331_l04 (f : X ⟶ Y) [IsSplitEpi f] : Epi f := inferInstance
abbrev SplitEpiCancels := @p331_l04 -- 331:4-6 | Retractions are epic. | CategoryTheory.IsSplitEpi.epi
theorem theorem_14_3_1 [Projective Z] (f : Y ⟶ Z) [Epi f] : IsSplitEpi f := by
  obtain ⟨s,right⟩ := Projective.factors (𝟙 Z) f
  exact ⟨⟨⟨s,right⟩⟩⟩
abbrev ProjectiveTargetSplitsEpis := @theorem_14_3_1 -- 331:7-13 | Lift the identity across the given epimorphism. | CategoryTheory.Projective.factors
theorem theorem_14_3_2 [Projective X] (retract : CategoricalRetract Y X) : Projective Y := by
  obtain ⟨r,split⟩ := retract
  constructor
  intro B C f e epic
  obtain ⟨lift,triangle⟩ := Projective.factors (r ≫ f) e
  exact ⟨section_ r ≫ lift,by rw [Category.assoc,triangle,← Category.assoc,IsSplitEpi.id,
    Category.id_comp]⟩
abbrev RetractOfProjective := @theorem_14_3_2 -- 331:22-31 | Precompose a lift with a section.

abbrev p332_l04 := @CategoryTheory.Injective
abbrev InjectiveObject := @p332_l04 -- 332:3-7 | Dual extension across monomorphisms. | CategoryTheory.Injective
abbrev p332_l10 (A : Type u) := Aᵒᵖ
abbrev DualCategory := p332_l10 -- 332:10 | Reverse the arrows. | Opposite
abbrev p332_l14 := @CategoryTheory.Functor
abbrev CovariantFunctor := @p332_l14 -- 332:14-17 | Structure-preserving action on objects and morphisms. | CategoryTheory.Functor
variable {B : Type w} [Category B]
theorem equation_14_3_3 (F : A ⥤ B) (X : A) : F.map (𝟙 X) = 𝟙 (F.obj X) := F.map_id X
abbrev FunctorUnit := @equation_14_3_3 -- 332:18-19 | Functors preserve identities. | CategoryTheory.Functor.map_id
theorem equation_14_3_4 (F : A ⥤ B) (f : X ⟶ Y) (g : Y ⟶ Z) :
    F.map (f ≫ g) = F.map f ≫ F.map g := F.map_comp f g
abbrev FunctorComposition := @equation_14_3_4 -- 332:20-23 | Functors preserve composites. | CategoryTheory.Functor.map_comp
abbrev p332_l39 (A B : Type*) [Category A] [Category B] := Aᵒᵖ ⥤ B
abbrev ContravariantFunctor := p332_l39 -- 332:39-41 | Reverse the source before applying a functor. | CategoryTheory.Functor
def example_14_3_9 (T : A) : Aᵒᵖ ⥤ Type v where
  obj X := X.unop ⟶ T
  map f := TypeCat.ofHom fun g => f.unop ≫ g
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp
abbrev TestArrowFunctor := @example_14_3_9 -- 332:42-50 | Hom into a fixed object acts by precomposition.

abbrev problem_14_3_1_coretraction (f : X ⟶ Y) := IsSplitMono f
abbrev Coretraction := @problem_14_3_1_coretraction -- 333:15 | Coretractions have left inverses. | CategoryTheory.IsSplitMono
theorem problem_14_3_7_a (f : X ⟶ Y) [IsSplitMono f] : Mono f := inferInstance
abbrev CoretractionsMonic := @problem_14_3_7_a -- 333:33-34 | Every coretraction is monic.
abbrev problem_14_3_8_def (f : X ⟶ Y) := IsIso f
abbrev InvertibleArrow := @problem_14_3_8_def -- 333:35-37 | A two-sided inverse. | CategoryTheory.IsIso
theorem problem_14_3_8 (f : X ⟶ Y) : IsIso f ↔ IsSplitEpi f ∧ IsSplitMono f := by
  constructor
  · intro iso; exact ⟨inferInstance,inferInstance⟩
  rintro ⟨right,left⟩
  exact isIso_of_mono_of_isSplitEpi f
abbrev InvertibleExactlyBothSplittings := @problem_14_3_8 -- 333:35-39 | Left and right splittings suffice. | CategoryTheory.isIso_of_mono_of_isSplitEpi
def problem_14_3_11_def (f : X ⟶ Y) := Mono f ∧ ¬ IsIso f
abbrev ProperSubobjectBy := @problem_14_3_11_def -- 333:45-46 | A noninvertible monomorphism.
abbrev problem_14_3_101_def := @Balanced
abbrev BalancedCategory := @problem_14_3_101_def -- 334:18-19 | Every bimorphism is invertible. | CategoryTheory.Balanced
def problem_14_3_102_def (X : A) := ∀ f : X ⟶ X, Epi f → Mono f → IsIso f
abbrev ReversibleObject := @problem_14_3_102_def -- 334:22-23 | Require invertibility only for endomorphisms that cancel on both sides.
abbrev problem_14_3_104_def (f : X ⟶ Y) := Epi f
abbrev QuotientBy := @problem_14_3_104_def -- 334:27-28 | A specified epimorphism presents a quotient object. | CategoryTheory.Epi

theorem problem_14_3_105_a [CategoryTheory.Injective X] (f : X ⟶ Y) [Mono f] :
    IsSplitMono f := by
  obtain ⟨r,left⟩ := CategoryTheory.Injective.factors (𝟙 X) f
  exact ⟨⟨⟨r,left⟩⟩⟩
abbrev InjectiveSourceSplitsMonos := @problem_14_3_105_a -- 334:31-32 | Extend the identity across a monomorphism from an injective object.
abbrev p332_l07 := @problem_14_3_105_a
abbrev DualSplittingObservation := @p332_l07 -- 332:7-9 | Monomorphisms from injective objects have left inverses.
theorem problem_14_3_105_b [CategoryTheory.Injective X] (retract : CategoricalRetract Y X) :
    CategoryTheory.Injective Y := by
  obtain ⟨r,split⟩ := retract
  constructor
  intro S T f i monic
  obtain ⟨extension,agrees⟩ := CategoryTheory.Injective.factors (f ≫ section_ r) i
  exact ⟨extension ≫ r,by rw [← Category.assoc,agrees,Category.assoc,IsSplitEpi.id,Category.comp_id]⟩
abbrev RetractOfInjective := @problem_14_3_105_b -- 334:31-32 | Extend into the larger object and project back.

abbrev problem_14_3_111 := UniformSpaceCat.completionFunctor
abbrev UniformCompletionFunctor := problem_14_3_111 -- 334:52-53 | Separated completion with the extension of each uniformly continuous arrow. | UniformSpaceCat.completionFunctor

end Wilansky.TopologyForAnalysis.Chapter14
