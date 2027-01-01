import Laures.ABasicCourseInTopology.Chapter10.Equivalence
import Mathlib.Topology.Sheaves.Sheafify
import Mathlib.CategoryTheory.Adjunction.Unique

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter10
open CategoryTheory TopologicalSpace Opposite
universe u
variable {X : TopCat.{u}}

def definition_10_3_1 (X : TopCat.{u}) : SetPresheaf X ⥤ SetSheaf X :=
  EtaleFunctor X ⋙ etaleSections X
abbrev GeometricSheafification := definition_10_3_1

def theorem_10_3_2 (X : TopCat.{u}) :
    GeometricSheafification X ⊣ TopCat.Sheaf.forget (Type u) X :=
  ((GermSectionAdjunction X).comp (SheafEtaleEquivalence X).symm.toAdjunction).ofNatIsoRight
    (Functor.isoWhiskerRight (SheafEtaleEquivalence X).unitIso.symm
      (TopCat.Sheaf.forget (Type u) X))
abbrev SheafificationAdjunction := theorem_10_3_2

-- The second morphisms are between presheaves because of Errata Laures-037.
def p220_l27_corrected (family : SetPresheaf X) (target : SetSheaf X) :
    ((GeometricSheafification X).obj family ⟶ target) ≃ (family ⟶ target.presheaf) :=
  (SheafificationAdjunction X).homEquiv family target
abbrev FreeSheafHomEquivalence := @p220_l27_corrected

theorem p220_l28 (family : SetPresheaf X) (target : SetSheaf X)
    (arrow : (GeometricSheafification X).obj family ⟶ target) :
    FreeSheafHomEquivalence family target arrow =
      (SheafificationAdjunction X).unit.app family ≫ arrow.1 := rfl
abbrev RestrictAlongUniversalMap := @p220_l28

def stalkwiseExtension {family : SetPresheaf X} {target : SetSheaf X}
    (arrow : family ⟶ target.presheaf)
    (invertible : ∀ point : X,
      IsIso ((TopCat.Presheaf.stalkFunctor (Type u) point).map arrow)) :
    (presheafToSheaf (Opens.grothendieckTopology X) (Type u)).obj family ≅ target := by
  let site := Opens.grothendieckTopology X
  let extension : (presheafToSheaf site (Type u)).obj family ⟶ target :=
    ObjectProperty.homMk (sheafifyLift site arrow target.property)
  have factor : toSheafify site family ≫ extension.1 = arrow :=
    toSheafify_sheafifyLift site arrow target.property
  letI stalkMaps : ∀ point : X,
      IsIso ((TopCat.Presheaf.stalkFunctor (Type u) point).map extension.1) := by
    intro point
    let stalk := TopCat.Presheaf.stalkFunctor (Type u) point
    letI : IsIso (stalk.map (toSheafify site family)) :=
      TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso point (Type u) family
    letI : IsIso (stalk.map (toSheafify site family) ≫ stalk.map extension.1) := by
      have mapped : stalk.map (toSheafify site family) ≫ stalk.map extension.1 = stalk.map arrow :=
        (stalk.map_comp (toSheafify site family) extension.1).symm.trans
          (congrArg (fun f : family ⟶ target.presheaf => stalk.map f) factor)
      exact mapped.symm ▸ (show IsIso (stalk.map arrow) from invertible point)
    exact IsIso.of_isIso_comp_left (stalk.map (toSheafify site family)) _
  exact @asIso _ _ _ _ extension
    ((TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso extension).mpr stalkMaps)

def constantMap (X : TopCat.{u}) (labels : Type u) [TopologicalSpace labels]
    [DiscreteTopology labels] :
    ConstantPresheaf X labels ⟶ (LocallyConstantSheaf X labels).presheaf where
  app _ := ↾fun label => ⟨fun _ => label, continuous_const⟩
  naturality := by intros; rfl

def example_10_3_3 (X : TopCat.{u}) (labels : Type u) [TopologicalSpace labels]
    [DiscreteTopology labels] :
    (GeometricSheafification X).obj (ConstantPresheaf X labels) ≅
      LocallyConstantSheaf X labels := by
  let inclusion := constantMap X labels
  have invertible (point : X) :
      IsIso ((TopCat.Presheaf.stalkFunctor (Type u) point).map inclusion) := by
    let evaluate := EvaluateLocallyConstantGerm labels point
    let source := ConstantPresheaf X labels
    let map := (TopCat.Presheaf.stalkFunctor (Type u) point).map inclusion
    have constantValue (region : Opens X) (member : point ∈ region) (label : labels) :
        evaluate (map (source.germ region point member label)) = label := by
      refine (congrArg evaluate
        (TopCat.Presheaf.stalkFunctor_map_germ_apply region point member inclusion label)).trans ?_
      exact TopCat.stalkToFiber_germ (TopCat.continuousLocal X labels) region point member
        (inclusion.app (op region) label)
    apply (isIso_iff_bijective _).mpr
    apply (Function.Bijective.of_comp_iff' evaluate.bijective _).mp
    constructor
    · intro first second equality
      obtain ⟨west, inWest, left, rfl⟩ := source.exists_germ_eq first
      obtain ⟨east, inEast, right, rfl⟩ := source.exists_germ_eq second
      change evaluate (map _) = evaluate (map _) at equality
      rw [constantValue, constantValue] at equality
      exact source.germ_ext (west ⊓ east) ⟨inWest, inEast⟩
        (Opens.infLELeft _ _) (Opens.infLERight _ _) equality
    · exact fun label => ⟨_, constantValue ⊤ trivial label⟩
  exact ((SheafificationAdjunction X).leftAdjointUniq
    (sheafificationAdjunction (Opens.grothendieckTopology X) (Type u))).app _ ≪≫
      stalkwiseExtension (target := LocallyConstantSheaf X labels) inclusion invertible
abbrev ConstantPresheafBecomesLocallyConstant := example_10_3_3

end Laures.ABasicCourseInTopology.Chapter10
