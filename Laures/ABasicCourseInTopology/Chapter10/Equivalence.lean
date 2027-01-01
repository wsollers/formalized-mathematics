import Laures.ABasicCourseInTopology.Chapter10.Evaluation

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter10
open CategoryTheory TopologicalSpace Opposite
universe u
variable {X : TopCat.{u}}

abbrev etaleSections (X : TopCat.{u}) := (localProjections X).ι ⋙ SectionsFunctor X
abbrev etalePresheaves (X : TopCat.{u}) :=
  etaleSections X ⋙ TopCat.Sheaf.forget (Type u) X
abbrev realizeSheaves (X : TopCat.{u}) :=
  TopCat.Sheaf.forget (Type u) X ⋙ EtaleFunctor X

def p218_l19 (X : TopCat.{u}) : 𝟭 (SetPresheaf X) ⟶ EtaleFunctor X ⋙ etalePresheaves X where
  app family := germLift (𝟙 X) family
  naturality := by
    intro source target arrow
    apply TopCat.Presheaf.ext
    intro region
    refine ConcreteCategory.hom_ext _ _ fun value => ?_
    exact Subtype.ext (funext fun point => (mapGerms_section arrow value point).symm)
abbrev GermUnit := p218_l19

def etaleCounit (X : TopCat.{u}) : etalePresheaves X ⋙ EtaleFunctor X ⟶ 𝟭 (EtaleOver X) where
  app space := ObjectProperty.homMk (EvaluateSectionGerm space.obj)
  naturality := by
    intro source target arrow
    apply (localProjections X).ι.map_injective
    apply Over.OverMorphism.ext
    ext germ
    change (EvaluateSectionGerm target.obj).left
      (mapGerms ((SectionsFunctor X).map arrow.hom).1 germ) =
      arrow.hom.left ((EvaluateSectionGerm source.obj).left germ)
    induction germ using germ_induction with
    | basic region lift point =>
      let onSections : SectionPresheaf source.obj.hom ⟶ SectionPresheaf target.obj.hom :=
        ((SectionsFunctor X).map arrow.hom).1
      refine (congrArg (EvaluateSectionGerm target.obj).left
        (mapGerms_section onSections lift point)).trans ?_
      refine (evaluation_section target.obj (onSections.app (op region) lift) point).trans ?_
      exact congrArg arrow.hom.left (evaluation_section source.obj lift point).symm

def p219_l13 (X : TopCat.{u}) : EtaleFunctor X ⊣ etalePresheaves X where
  unit := GermUnit X
  counit := etaleCounit X
  left_triangle_components family := by
    apply (localProjections X).ι.map_injective
    apply Over.OverMorphism.ext
    ext germ
    change (EvaluateSectionGerm (Over.mk (GermProjection family))).left
      (mapGerms (germLift (𝟙 X) family) germ) = germ
    induction germ using germ_induction with
    | basic region value point =>
      rw [mapGerms_section, evaluation_section]
      rfl
  right_triangle_components space := by
    apply TopCat.Presheaf.ext
    intro region
    refine ConcreteCategory.hom_ext _ _ fun lift => ?_
    exact Subtype.ext (funext fun point => evaluation_section space.obj lift point)
abbrev GermSectionAdjunction := p219_l13

lemma unit_stalk (family : SetPresheaf X) (point : X) :
    IsIso ((TopCat.Presheaf.stalkFunctor (Type u) point).map ((GermUnit X).app family)) := by
  apply (isIso_iff_bijective _).mpr
  let comparison := liftStalk (𝟙 X) family point
  apply (Function.Bijective.of_comp_iff' comparison.bijective _).mp
  have identity : comparison ∘
      (TopCat.Presheaf.stalkFunctor (Type u) point).map ((GermUnit X).app family) = id := by
    funext germ
    obtain ⟨region, member, value, rfl⟩ := family.exists_germ_eq germ
    let onSections : family ⟶ SectionPresheaf (GermProjection family) :=
      (GermUnit X).app family
    refine (congrArg comparison
      (TopCat.Presheaf.stalkFunctor_map_germ_apply region point member onSections value)).trans ?_
    exact liftStalk_germ (𝟙 X) family point region member value
  rw [identity]
  exact Function.bijective_id

def theorem_10_2_6_adjunction (X : TopCat.{u}) : realizeSheaves X ⊣ etaleSections X where
  unit :=
    { app := fun family => ObjectProperty.homMk ((GermUnit X).app family.presheaf)
      naturality := by
        intro _ _ arrow
        apply (TopCat.Sheaf.forget _ X).map_injective
        exact (GermUnit X).naturality arrow.1 }
  counit := etaleCounit X
  left_triangle_components family := (GermSectionAdjunction X).left_triangle_components
    family.presheaf
  right_triangle_components space := by
    apply (TopCat.Sheaf.forget _ X).map_injective
    exact (GermSectionAdjunction X).right_triangle_components space
abbrev EtaleSheafAdjunction := theorem_10_2_6_adjunction

theorem p218_l23 (family : SetSheaf X) : IsIso ((EtaleSheafAdjunction X).unit.app family) := by
  letI : ∀ point : X, IsIso ((TopCat.Presheaf.stalkFunctor (Type u) point).map
      ((EtaleSheafAdjunction X).unit.app family).1) := unit_stalk family.presheaf
  exact TopCat.Presheaf.isIso_of_stalkFunctor_map_iso _
abbrev RecoverSheafByGerms := @p218_l23

def theorem_10_2_6 (X : TopCat.{u}) : SetSheaf X ≌ EtaleOver X := by
  letI : ∀ family, IsIso ((EtaleSheafAdjunction X).unit.app family) := RecoverSheafByGerms
  letI : ∀ space, IsIso ((EtaleSheafAdjunction X).counit.app space) := by
    intro space
    letI : IsIso ((localProjections X).ι.map ((EtaleSheafAdjunction X).counit.app space)) :=
      EvaluationIsEtaleIsomorphism space.obj space.property
    exact isIso_of_fully_faithful (localProjections X).ι _
  exact (EtaleSheafAdjunction X).toEquivalence
abbrev SheafEtaleEquivalence := theorem_10_2_6

section Triangles
variable {Source Target : Type*} [Category* Source] [Category* Target]
  {left : Source ⥤ Target} {right : Target ⥤ Source}

-- The co-unit starts at `L` after `R` because of Errata Laures-036.
def exercise_10_2_167_forward (bijections : Adjunction.CoreHomEquiv left right) :
    Σ unitMap : 𝟭 Source ⟶ left ⋙ right,
      { counitMap : right ⋙ left ⟶ 𝟭 Target //
        (∀ source, left.map (unitMap.app source) ≫ counitMap.app (left.obj source) = 𝟙 _) ∧
        (∀ target, unitMap.app (right.obj target) ≫ right.map (counitMap.app target) = 𝟙 _) } :=
  let adjunction := Adjunction.mkOfHomEquiv bijections
  ⟨adjunction.unit, adjunction.counit, adjunction.left_triangle_components,
    adjunction.right_triangle_components⟩
abbrev TrianglesFromNaturalBijections := @exercise_10_2_167_forward

def exercise_10_2_167_converse (unitMap : 𝟭 Source ⟶ left ⋙ right)
    (counitMap : right ⋙ left ⟶ 𝟭 Target)
    (leftTriangle : ∀ source,
      left.map (unitMap.app source) ≫ counitMap.app (left.obj source) = 𝟙 _)
    (rightTriangle : ∀ target,
      unitMap.app (right.obj target) ≫ right.map (counitMap.app target) = 𝟙 _) :
    left ⊣ right := ⟨unitMap, counitMap, leftTriangle, rightTriangle⟩
abbrev AdjunctionFromTriangles := @exercise_10_2_167_converse

end Triangles
end Laures.ABasicCourseInTopology.Chapter10
