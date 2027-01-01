import Laures.ABasicCourseInTopology.Chapter10.Sheafification
import Laures.ABasicCourseInTopology.Chapter10.Restriction
import Laures.ABasicCourseInTopology.Chapter02.Pullback
import Mathlib.CategoryTheory.Adjunction.Limits

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter10
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
universe u
variable {X Y : TopCat.{u}} (along : X ⟶ Y)

abbrev p221_l07 := Opens.map along
abbrev InverseImageOfOpens := @p221_l07

abbrev p221_l10 := TopCat.Presheaf.pushforward (Type u) along
abbrev DirectImagePresheaf := @p221_l10

theorem remark_10_3_4 {family : SetPresheaf X} (glues : family.IsSheaf) :
    ((DirectImagePresheaf along).obj family).IsSheaf :=
  TopCat.Sheaf.pushforward_sheaf_of_sheaf along glues
abbrev DirectImagePreservesGluing := @remark_10_3_4

abbrev directImage := TopCat.Sheaf.pushforward (Type u) along

def pulledSections (family : SetSheaf Y) : SetSheaf X :=
  TopCat.subsheafToTypes (liftCondition along (GermProjection family.presheaf))

def p221_l31 (family : SetSheaf Y) :
    (pulledSections along family).presheaf ≅
      SectionPresheaf (TopCat.ofHom (Chapter02.leftProjection along.hom
        (GermProjection family.presheaf).hom)) :=
  NatIso.ofComponents (fun _ =>
    { hom := ↾fun lift =>
        ⟨fun point => ⟨(point.val, lift.val point), (lift.property.2 point).symm⟩,
          (continuous_subtype_val.prodMk lift.property.1).subtype_mk _, fun _ => rfl⟩
      inv := ↾fun lift =>
        ⟨fun point => (lift.val point).val.2, (continuous_subtype_val.comp lift.property.1).snd,
          fun point => (lift.val point).property.symm.trans (congrArg along (lift.property.2 point))⟩
      hom_inv_id := rfl
      inv_hom_id := by
        refine ConcreteCategory.hom_ext _ _ fun lift => ?_
        exact Subtype.ext (funext fun point =>
          Subtype.ext (Prod.ext (lift.property.2 point).symm rfl)) })
    (by intros; rfl)
abbrev SectionsOfEtaleBaseChange := @p221_l31

def p222_l07 (family : SetSheaf Y) :
    family ⟶ (directImage along).obj (pulledSections along family) :=
  ObjectProperty.homMk (germLift along family.presheaf)
abbrev SectionAlongPreimage := @p222_l07

def pullbackByGerms (family : SetSheaf Y) (result : SetSheaf X)
    (transport : family.presheaf ⟶ (DirectImagePresheaf along).obj result.presheaf)
    (criterion : ∀ (point : X)
      (onGerms : Stalk family.presheaf (along point) → Stalk result.presheaf point),
      (∀ (region : Opens Y) (member : along point ∈ region) (value : Sections family.presheaf region),
        onGerms (family.presheaf.germ region (along point) member value) =
          result.presheaf.germ ((Opens.map along).obj region) point member
            (transport.app (op region) value)) → Function.Bijective onGerms) :
    (TopCat.Sheaf.pullback (Type u) along).obj family ≅ result := by
  let adjunction := TopCat.Presheaf.pullbackPushforwardAdjunction (Type u) along
  let original := family.presheaf
  let target := result.presheaf
  let map : (TopCat.Presheaf.pullback (Type u) along).obj original ⟶ target :=
    (adjunction.homEquiv original target).symm transport
  have factors : adjunction.unit.app original ≫ (DirectImagePresheaf along).map map =
      transport :=
    (adjunction.homEquiv original target).apply_symm_apply _
  refine (TopCat.Sheaf.pullbackIso (Type u) along).app family ≪≫
    stalkwiseExtension (target := result) map ?_
  intro point
  let before := TopCat.Presheaf.stalkPullbackIso (Type u) along original point
  let onStalks := (TopCat.Presheaf.stalkFunctor (Type u) point).map map
  apply (isIso_iff_bijective _).mpr
  apply (Function.Bijective.of_comp_iff onStalks before.toEquiv.bijective).mp
  apply criterion point
  intro region member value
  have generated : before.hom (original.germ region (along point) member value) =
      ((TopCat.Presheaf.pullback (Type u) along).obj original).germ
        ((Opens.map along).obj region) point member
        ((adjunction.unit.app original).app (op region) value) :=
    ConcreteCategory.congr_hom
      (TopCat.Presheaf.germ_stalkPullbackHom (Type u) along original point region member) value
  have factorsHere : map.app (op ((Opens.map along).obj region))
      ((adjunction.unit.app original).app (op region) value) =
      transport.app (op region) value :=
    ConcreteCategory.congr_hom (NatTrans.congr_app factors (op region)) value
  change onStalks (before.hom (original.germ region (along point) member value)) = _
  refine (congrArg onStalks generated).trans ?_
  refine (TopCat.Presheaf.stalkFunctor_map_germ_apply ((Opens.map along).obj region) point member
    map ((adjunction.unit.app original).app (op region) value)).trans ?_
  exact congrArg (target.germ ((Opens.map along).obj region) point member) factorsHere

def pullbackComparison (family : SetSheaf Y) :
    (TopCat.Sheaf.pullback (Type u) along).obj family ≅ pulledSections along family := by
  refine pullbackByGerms along family _ (germLift along family.presheaf) ?_
  intro point onGerms generated
  let after := liftStalk along family.presheaf point
  have composite : after ∘ onGerms = id := by
    funext germ
    obtain ⟨region, member, value, rfl⟩ := family.presheaf.exists_germ_eq germ
    rw [Function.comp_apply, generated]
    exact liftStalk_germ along family.presheaf point region member value
  apply (Function.Bijective.of_comp_iff' after.bijective _).mp
  rw [composite]; exact Function.bijective_id

def p221_l30 : SetSheaf Y ⥤ SetSheaf X where
  obj := pulledSections along
  map {source target} arrow :=
    (pullbackComparison along source).inv ≫ (TopCat.Sheaf.pullback (Type u) along).map arrow ≫
      (pullbackComparison along target).hom
  map_id _ := by simp
  map_comp _ _ := by simp
abbrev GeometricPullback := @p221_l30

def comparePullbacks : TopCat.Sheaf.pullback (Type u) along ≅ GeometricPullback along :=
  NatIso.ofComponents (pullbackComparison along) (by
    intro source target arrow
    change _ = _ ≫ (pullbackComparison along source).inv ≫ _ ≫ _
    simp)

def theorem_10_3_6 : GeometricPullback along ⊣ directImage along :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) along).ofNatIsoLeft (comparePullbacks along)
abbrev InverseImageDirectImageAdjunction := @theorem_10_3_6

-- The stalk map is included because of Errata Laures-038.
def p222_l12_corrected (family : SetSheaf X) :
    (GeometricPullback along).obj ((directImage along).obj family) ⟶ family :=
  (InverseImageDirectImageAdjunction along).counit.app family
abbrev DirectImageCounit := @p222_l12_corrected

theorem p222_l13 (family : SetSheaf X) (region : Opens Y) (point : X)
    (member : along point ∈ region)
    (value : Sections ((directImage along).obj family).presheaf region) :
    TopCat.Presheaf.stalkPushforward (Type u) along family.presheaf point
      (((directImage along).obj family).presheaf.germ region (along point) member value) =
      family.presheaf.germ ((Opens.map along).obj region) point member value :=
  ConcreteCategory.congr_hom
    (TopCat.Presheaf.stalkPushforward_germ (Type u) along family.presheaf region point member)
      value
abbrev ReadDirectImageGermAtChosenPoint := @p222_l13

def stalkOnPullback (family : SetSheaf Y) (point : X) :
    Stalk ((GeometricPullback along).obj family).presheaf point ≃ Stalk family.presheaf (along point) :=
  liftStalk along family.presheaf point

def exercise_10_3_168 (region : Opens Y) :
    GeometricPullback region.inclusion' ≅ RestrictionToOpen region :=
  (comparePullbacks region.inclusion').symm ≪≫ region.isOpenEmbedding.sheafPullbackIso (Type u)
abbrev OpenPullbackIsRestriction := @exercise_10_3_168

theorem exercise_10_3_170 : PreservesLimitsOfShape WalkingCospan (directImage along) := by
  letI := (InverseImageDirectImageAdjunction along).isRightAdjoint
  infer_instance
abbrev DirectImagePreservesPullbacks := @exercise_10_3_170

end Laures.ABasicCourseInTopology.Chapter10
