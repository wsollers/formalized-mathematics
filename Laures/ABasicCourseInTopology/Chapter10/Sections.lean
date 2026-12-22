import Mathlib.Topology.Sheaves.LocalPredicate
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Topology.Sheaves.Over
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.CategoryTheory.Limits.Types.Products

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter10
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
universe u
variable {X Y E : TopCat.{u}}

abbrev definition_10_1_1 (X : TopCat.{u}) := Opens X
abbrev OpenSite := definition_10_1_1

abbrev definition_10_1_2 (X : TopCat.{u}) := X.Presheaf (Type u)
abbrev SetPresheaf := definition_10_1_2

abbrev p214_l08 (family : SetPresheaf X) (region : Opens X) := family.obj (op region)
abbrev Sections := @p214_l08

def p214_l10 (family : SetPresheaf X) {small large : Opens X} (inside : small ≤ large) :
    Sections family large → Sections family small :=
  family.map (homOfLE inside).op
abbrev RestrictSection := @p214_l10

abbrev example_10_1_3_real (X : TopCat.{u}) :=
  TopCat.subpresheafToTypes (TopCat.continuousPrelocal X ℝ)
abbrev ContinuousRealPresheaf := example_10_1_3_real

/-- A lift of `along` is a section of the pulled-back projection with its
forced first coordinate suppressed. -/
def liftCondition (along : X ⟶ Y) (projection : E ⟶ Y) :
    TopCat.LocalPredicate fun _ : X => E :=
  (TopCat.continuousLocal X E).and
    { pred := fun {region} lift => ∀ point : region, projection (lift point) = along point
      res := fun inclusion _ over point => over (inclusion point)
      locality := by
        intro region lift locally point
        obtain ⟨patch, member, _, over⟩ := locally point
        exact over ⟨point, member⟩ }

def liftSheaf (along : X ⟶ Y) (projection : E ⟶ Y) : SetPresheaf X :=
  (TopCat.subsheafToTypes (liftCondition along projection)).presheaf

def example_10_1_3_sections (projection : E ⟶ X) : SetPresheaf X :=
  liftSheaf (𝟙 X) projection
abbrev SectionPresheaf := @example_10_1_3_sections

def example_10_1_3_representable (region : Opens X) :
    SectionPresheaf region.inclusion' ≅ yoneda.obj region :=
  NatIso.ofComponents (fun domain =>
    { hom := ↾fun lift => homOfLE (fun point member => by
        have over : (lift.val ⟨point, member⟩).val = point := lift.property.2 _
        exact over ▸ (lift.val ⟨point, member⟩).property)
      inv := ↾fun (inclusion : unop domain ⟶ region) =>
        ⟨Opens.inclusion inclusion.le, (Opens.isOpenEmbedding_of_le inclusion.le).continuous,
          fun _ => rfl⟩
      hom_inv_id := by
        refine ConcreteCategory.hom_ext _ _ fun lift => ?_
        apply Subtype.ext
        funext point
        apply Subtype.ext
        exact (lift.property.2 point).symm
      inv_hom_id := ConcreteCategory.hom_ext _ _ fun _ =>
        @Subsingleton.elim (unop domain ⟶ region) _ _ _ })
    (by
      intro _ target _
      exact ConcreteCategory.hom_ext _ _ fun _ =>
        @Subsingleton.elim (unop target ⟶ region) _ _ _)
abbrev InclusionSectionsRepresentable := @example_10_1_3_representable

abbrev example_10_1_3_constant (X : TopCat.{u}) (labels : Type u) : SetPresheaf X :=
  (Functor.const (Opens X)ᵒᵖ).obj labels
abbrev ConstantPresheaf := example_10_1_3_constant

theorem p214_l24 {source target : SetPresheaf X} (transformation : source ⟶ target)
    {small large : Opens X} (inside : small ≤ large) (value : Sections source large) :
    transformation.app (op small) (RestrictSection source inside value) =
      RestrictSection target inside (transformation.app (op large) value) :=
  ConcreteCategory.congr_hom (transformation.naturality (homOfLE inside).op) value
abbrev MorphismCommutesWithRestriction := @p214_l24

abbrev definition_10_1_4 (X : TopCat.{u}) := X.Sheaf (Type u)
abbrev SetSheaf := definition_10_1_4

theorem p215_l04 (family : SetPresheaf X) :
    family.IsSheaf ↔ family.IsSheafUniqueGluing :=
  TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing family
abbrev SheafExactlyUniqueGluing := @p215_l04

def example_10_1_5_sections (projection : E ⟶ X) : SetSheaf X :=
  TopCat.subsheafToTypes (liftCondition (𝟙 X) projection)
abbrev SectionSheaf := @example_10_1_5_sections

def example_10_1_5_functor (X : TopCat.{u}) : Over X ⥤ SetSheaf X where
  obj space := SectionSheaf space.hom
  map {source target} arrow := ObjectProperty.homMk
    { app := fun _ => ↾fun lift =>
        ⟨arrow.left ∘ lift.val, arrow.left.hom.continuous.comp lift.property.1, fun point =>
          (ConcreteCategory.congr_hom (Over.w arrow) (lift.val point)).trans
            (lift.property.2 point)⟩
      naturality := by intros; rfl }
  map_id _ := rfl
  map_comp _ _ := rfl
abbrev SectionsFunctor := example_10_1_5_functor

def example_10_1_5_projection (X : TopCat.{u}) :
    SectionPresheaf (TopCat.ofHom (⟨Prod.fst, continuous_fst⟩ : C(X × ℝ, X))) ≅
      ContinuousRealPresheaf X :=
  NatIso.ofComponents (fun _ =>
    { hom := ↾fun lift => ⟨fun point => (lift.val point).2, lift.property.1.snd⟩
      inv := ↾fun value =>
        ⟨fun point => (point.val, value.val point),
          continuous_subtype_val.prodMk value.property, fun _ => rfl⟩
      hom_inv_id := by
        refine ConcreteCategory.hom_ext _ _ fun lift => ?_
        apply Subtype.ext
        funext point
        apply Prod.ext
        · exact (lift.property.2 point).symm
        · rfl
      inv_hom_id := rfl }) (by intros; rfl)
abbrev RealFunctionsAsProductSections := example_10_1_5_projection

theorem example_10_1_5_real (X : TopCat.{u}) : (ContinuousRealPresheaf X).IsSheaf :=
  TopCat.subpresheafToTypes.isSheaf (TopCat.continuousLocal X ℝ)
abbrev RealFunctionsGlue := example_10_1_5_real

theorem example_10_1_5_representable (region : Opens X) :
    TopCat.Presheaf.IsSheaf (X := X) (yoneda.obj region) :=
  TopCat.Presheaf.isSheaf_of_iso (InclusionSectionsRepresentable region)
    (SectionSheaf region.inclusion').property
abbrev RepresentableIsSheaf := @example_10_1_5_representable

def example_10_1_5_empty (family : SetSheaf X) : Unique (Sections family.presheaf ⊥) :=
  Types.isTerminalEquivUnique _ family.isTerminalOfEmpty
abbrev EmptySectionUnique := @example_10_1_5_empty

theorem p215_l21 (family : SetSheaf X) {first second : Opens X}
    (left : Sections family.presheaf first) (right : Sections family.presheaf second) :
    RestrictSection family.presheaf (bot_le : ⊥ ≤ first) left =
      RestrictSection family.presheaf (bot_le : ⊥ ≤ second) right := by
  letI := EmptySectionUnique family
  exact Subsingleton.elim _ _
abbrev RestrictionsAgreeOnEmpty := @p215_l21

theorem example_10_1_5_constant :
    ¬ (ConstantPresheaf (TopCat.of Bool) Bool).IsSheaf := by
  intro glues
  letI : Unique Bool := EmptySectionUnique ⟨_, glues⟩
  exact Bool.false_ne_true (Subsingleton.elim _ _)
abbrev ConstantPresheafNeedNotGlue := example_10_1_5_constant

theorem p215_l15 : IsLocallyConstant (id : Bool → Bool) ∧
    ¬ ∃ value : Bool, ∀ point : Bool, id point = value := by
  refine ⟨(IsLocallyConstant.iff_continuous _).mpr continuous_id, ?_⟩
  rintro ⟨value, constant⟩
  exact Bool.false_ne_true ((constant false).trans (constant true).symm)
abbrev LocalConstancyDoesNotForceConstancy := p215_l15

theorem p215_l17 {region : Opens X} (value : region → Y)
    (locally : ∀ point : region, ∃ (patch : Opens X) (_ : point.val ∈ patch)
      (inside : patch ⟶ region), Continuous fun test : patch => value (inside test)) :
    Continuous value :=
  (TopCat.continuousLocal X Y).locality value locally
abbrev ContinuityIsLocal := @p215_l17

def example_10_1_5_locallyConstant (X : TopCat.{u}) (labels : Type u)
    [TopologicalSpace labels] [DiscreteTopology labels] : SetSheaf X :=
  TopCat.subsheafToTypes (TopCat.continuousLocal X labels)
abbrev LocallyConstantSheaf := example_10_1_5_locallyConstant

theorem p215_l19 {labels : Type u} [TopologicalSpace labels] [DiscreteTopology labels]
    (region : Opens X) (value : region → labels) :
    IsLocallyConstant value ↔ (TopCat.continuousLocal X labels).pred value :=
  IsLocallyConstant.iff_continuous value
abbrev LocallyConstantExactlyDiscreteContinuous := @p215_l19

end Laures.ABasicCourseInTopology.Chapter10
