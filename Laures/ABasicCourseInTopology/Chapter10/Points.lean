import Laures.ABasicCourseInTopology.Chapter10.Pullback

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter10
open CategoryTheory TopologicalSpace Opposite
open scoped Classical
universe u
variable {X : TopCat.{u}}

abbrev toPoint (X : TopCat.{u}) : X ⟶ PointSpace.{u} :=
  TopCat.ofHom (ContinuousMap.const X PUnit.unit)

abbrev fromPoint (point : X) : PointSpace.{u} ⟶ X :=
  TopCat.ofHom (ContinuousMap.const PointSpace point)

def example_10_3_5_global (family : SetSheaf X) :
    (globalSections PointSpace).obj ((directImage (toPoint X)).obj family) ≃
      Sections family.presheaf ⊤ := Equiv.refl _
abbrev PushToPointGivesGlobalSections := @example_10_3_5_global

def pointStalk (family : SetSheaf PointSpace.{u}) :
    Sections family.presheaf ⊤ ≃ Stalk family.presheaf PUnit.unit := by
  refine Equiv.ofBijective (family.presheaf.germ ⊤ PUnit.unit trivial) ⟨?_, ?_⟩
  · intro first second sameGerm
    apply TopCat.Presheaf.section_ext family
    rintro ⟨⟩ _
    exact sameGerm
  · intro germ
    obtain ⟨region, member, value, equality⟩ := family.presheaf.exists_germ_eq germ
    have full : region = ⊤ := top_unique (wholePoint (region := region)
      ⟨PUnit.unit, member⟩).le
    subst region
    exact ⟨value, equality⟩

def example_10_3_5_skyscraper (point : X) (family : SetSheaf PointSpace.{u}) :
    (directImage (fromPoint point)).obj family ≅
      Skyscraper point ((globalSections PointSpace).obj family) := by
  let labels := (globalSections PointSpace).obj family
  let tower := Skyscraper (X := PointSpace.{u}) PUnit.unit labels
  have globalTower : (globalSections PointSpace).obj tower = labels := by
    change (if PUnit.unit ∈ (⊤ : Opens PointSpace.{u}) then labels else _) = _
    exact if_pos trivial
  let equivalence := SheavesOnPointAreSets.{u}
  let replace : family ≅ tower :=
    equivalence.fullyFaithfulFunctor.preimageIso (eqToIso globalTower.symm)
  refine (directImage (fromPoint point)).mapIso replace ≪≫ ?_
  apply (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology X) (Type u)).preimageIso
  exact eqToIso (skyscraperPresheaf_eq_pushforward point labels).symm
abbrev PushFromPointGivesSkyscraper := @example_10_3_5_skyscraper

def example_10_3_7_stalk (point : X) (family : SetSheaf X) :
    (globalSections PointSpace).obj ((GeometricPullback (fromPoint point)).obj family) ≃
      Stalk family.presheaf point :=
  (pointStalk _).trans (stalkOnPullback (fromPoint point) family PUnit.unit)
abbrev PullToPointGivesStalk := @example_10_3_7_stalk

def pointLabels (family : SetSheaf PointSpace.{u}) :
    (globalSections PointSpace).obj family ≃ EtaleSpace family.presheaf where
  toFun value := ⟨PUnit.unit, pointStalk family value⟩
  invFun germ := (pointStalk family).symm
    ((Subsingleton.elim germ.base PUnit.unit) ▸ germ.germ)
  left_inv value := (pointStalk family).symm_apply_apply value
  right_inv := by
    rintro ⟨⟨⟩, germ⟩
    exact congrArg (fun value => (⟨PUnit.unit, value⟩ : EtaleSpace family.presheaf))
      ((pointStalk family).apply_symm_apply germ)

def example_10_3_7_locallyConstant (X : TopCat.{u}) (family : SetSheaf PointSpace.{u})
    [TopologicalSpace ((globalSections PointSpace).obj family)]
    [DiscreteTopology ((globalSections PointSpace).obj family)] :
    ((GeometricPullback (toPoint X)).obj family).presheaf ≅
      (LocallyConstantSheaf X ((globalSections PointSpace).obj family)).presheaf := by
  let labels := pointLabels family
  letI : DiscreteTopology (EtaleSpace family.presheaf) :=
    (GermProjectionLocalHomeomorphism family.presheaf).comap_discreteTopology
  have encode : Continuous labels := continuous_of_discreteTopology
  have decode : Continuous labels.symm := continuous_of_discreteTopology
  refine NatIso.ofComponents (fun _ =>
    { hom := ↾fun lift => ⟨labels.symm ∘ lift.val, decode.comp lift.property.1⟩
      inv := ↾fun value =>
        ⟨labels ∘ value.val, encode.comp value.property, fun _ => Subsingleton.elim _ _⟩
      hom_inv_id := by
        refine ConcreteCategory.hom_ext _ _ fun lift => ?_
        exact Subtype.ext (funext fun point => labels.apply_symm_apply (lift.val point))
      inv_hom_id := by
        refine ConcreteCategory.hom_ext _ _ fun value => ?_
        exact Subtype.ext (funext fun point => labels.symm_apply_apply (value.val point)) })
    (by intros; rfl)
abbrev PullFromPointGivesLocallyConstant := example_10_3_7_locallyConstant

end Laures.ABasicCourseInTopology.Chapter10
