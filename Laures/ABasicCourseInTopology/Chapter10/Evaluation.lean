import Laures.ABasicCourseInTopology.Chapter10.Etale

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter10
open CategoryTheory TopologicalSpace Opposite
universe u
variable {X Y E : TopCat.{u}} (along : X ⟶ Y) (projection : E ⟶ Y)

abbrev evaluateLift (point : X) :=
  TopCat.stalkToFiber (liftCondition along projection) point

lemma evaluate_over (point : X) (germ : Stalk (liftSheaf along projection) point) :
    projection (evaluateLift along projection point germ) = along point := by
  obtain ⟨region, member, lift, rfl⟩ := (liftSheaf along projection).exists_germ_eq germ
  exact (congrArg projection
    (TopCat.stalkToFiber_germ (liftCondition along projection) region point member lift)).trans
      (lift.property.2 ⟨point, member⟩)

variable {projection}

lemma evaluation_injective (localHomeomorphism : IsLocalHomeomorph projection) (point : X) :
    Function.Injective (evaluateLift along projection point) := by
  apply TopCat.stalkToFiber_injective
  intro first second left leftLift right rightLift sameValue
  obtain ⟨zone, openZone, contains, injective⟩ :=
    localHomeomorphism.isLocallyInjective (left ⟨point, first.2⟩)
  obtain ⟨patch, west, east, inZone⟩ := commonOpen first second left leftLift.1 right
    rightLift.1 openZone contains (sameValue ▸ contains)
  exact ⟨patch, west, east, fun test => injective (inZone test).1 (inZone test).2
    ((leftLift.2 (west test)).trans (rightLift.2 (east test)).symm)⟩

lemma lift_through (localHomeomorphism : IsLocalHomeomorph projection)
    (point : X) (chosen : E) (over : projection chosen = along point) :
    ∃ germ : Stalk (liftSheaf along projection) point,
      evaluateLift along projection point germ = chosen := by
  let chart := localHomeomorphism.localInverseAt chosen
  let patch : Opens X := ⟨along ⁻¹' chart.source, chart.open_source.preimage along.hom.continuous⟩
  have member : point ∈ patch := by
    change along point ∈ chart.source
    rw [← over]; exact localHomeomorphism.apply_self_mem_localInverseAt_source
  let lift : Sections (liftSheaf along projection) patch :=
    ⟨fun test => chart (along test.val),
      chart.continuousOn.comp_continuous (along.hom.continuous.comp continuous_subtype_val)
        (fun test => test.property),
      fun test => localHomeomorphism.apply_localInverseAt_of_mem test.property⟩
  refine ⟨(liftSheaf along projection).germ patch point member lift, ?_⟩
  refine (TopCat.stalkToFiber_germ (liftCondition along projection) patch point member lift).trans ?_
  change chart (along point) = chosen
  rw [← over]; exact localHomeomorphism.localInverseAt_apply_self

def liftFiber (localHomeomorphism : IsLocalHomeomorph projection) (point : X) :
    Stalk (liftSheaf along projection) point ≃ {value : E // projection value = along point} :=
  Equiv.ofBijective (fun germ =>
    ⟨evaluateLift along projection point germ, evaluate_over along projection point germ⟩)
    ⟨fun _ _ equal => evaluation_injective along localHomeomorphism point (congrArg Subtype.val equal),
      fun value => by
        obtain ⟨germ, hits⟩ := lift_through along localHomeomorphism point value.val value.property
        exact ⟨germ, Subtype.ext hits⟩⟩

variable {along}

def p219_l06 (space : Over X) : (germSpaces X).obj (SectionPresheaf space.hom) ⟶ space := by
  let evaluate := fun germ : EtaleSpace (SectionPresheaf space.hom) =>
    evaluateLift (𝟙 X) space.hom germ.base germ.germ
  have continuous : Continuous evaluate := by
    apply continuousFromGerms
    intro region lift
    have evaluateSection : evaluate ∘ GermSection _ lift = lift.val :=
      funext fun point => TopCat.stalkToFiber_germ _ region point point.property lift
    rw [evaluateSection]
    exact lift.property.1
  exact Over.homMk (TopCat.ofHom ⟨evaluate, continuous⟩)
    (by ext germ; exact evaluate_over (𝟙 X) space.hom germ.base germ.germ)
abbrev EvaluateSectionGerm := @p219_l06

lemma evaluation_section (space : Over X) {region : Opens X}
    (lift : Sections (SectionPresheaf space.hom) region) (point : region) :
    (EvaluateSectionGerm space).left (GermSection _ lift point) = lift.val point :=
  TopCat.stalkToFiber_germ _ region point point.property lift

theorem p219_l11 (space : Over X) (localHomeomorphism : IsLocalHomeomorph space.hom) :
    IsIso (EvaluateSectionGerm space) := by
  let evaluate := (EvaluateSectionGerm space).left
  have locallyInvertible : IsLocalHomeomorph evaluate := by
    apply IsLocalHomeomorph.of_comp _ localHomeomorphism evaluate.hom.continuous
    rw [show space.hom ∘ evaluate = GermProjection (SectionPresheaf space.hom) from
      funext fun germ => evaluate_over (𝟙 X) space.hom germ.base germ.germ]
    exact GermProjectionLocalHomeomorphism _
  have bijective : Function.Bijective evaluate := by
    constructor
    · rintro ⟨point, first⟩ ⟨other, second⟩ equality
      have bases : point = other := (evaluate_over (𝟙 X) space.hom point first).symm.trans
        ((congrArg space.hom equality).trans (evaluate_over (𝟙 X) space.hom other second))
      subst other
      exact congrArg (TopCat.Presheaf.EtaleSpace.mk point)
        (evaluation_injective (𝟙 X) localHomeomorphism point equality)
    · intro value
      obtain ⟨germ, hits⟩ := lift_through (𝟙 X) localHomeomorphism (space.hom value) value rfl
      exact ⟨⟨space.hom value, germ⟩, hits⟩
  letI : IsIso ((Over.forget X).map (EvaluateSectionGerm space)) :=
    TopCat.isIso_of_bijective_of_isOpenMap evaluate bijective locallyInvertible.isOpenMap
  exact isIso_of_reflects_iso _ (Over.forget X)
abbrev EvaluationIsEtaleIsomorphism := @p219_l11

def stalkAsFiber (family : SetPresheaf X) (point : X) :
    Stalk family point ≃ {germ : EtaleSpace family // germ.base = point} where
  toFun element := ⟨⟨point, element⟩, rfl⟩
  invFun germ := germ.property ▸ germ.val.germ
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨_, element⟩, rfl⟩; rfl

def liftStalk (along : X ⟶ Y) (family : SetPresheaf Y) (point : X) :
    Stalk (liftSheaf along (GermProjection family)) point ≃ Stalk family (along point) :=
  (liftFiber along (GermProjectionLocalHomeomorphism family) point).trans
    (stalkAsFiber family (along point)).symm

def germLift (along : X ⟶ Y) (family : SetPresheaf Y) :
    family ⟶ (TopCat.Presheaf.pushforward (Type u) along).obj
      (liftSheaf along (GermProjection family)) where
  app region := ↾fun value =>
    ⟨fun point => GermSection family value ⟨along point.val, point.property⟩,
      (GermSectionContinuous value).comp
        ((along.hom.continuous.comp continuous_subtype_val).subtype_mk _), fun _ => rfl⟩
  naturality := by
    intro large small inclusion
    refine ConcreteCategory.hom_ext _ _ fun value => ?_
    apply Subtype.ext
    funext point
    exact congrArg (TopCat.Presheaf.EtaleSpace.mk (along point.val))
      (family.germ_res_apply' inclusion (along point.val) point.property value)

lemma liftStalk_germ (along : X ⟶ Y) (family : SetPresheaf Y) (point : X) (region : Opens Y)
    (member : along point ∈ region) (value : Sections family region) :
    liftStalk along family point
      ((liftSheaf along (GermProjection family)).germ ((Opens.map along).obj region) point member
        ((germLift along family).app (op region) value)) = family.germ region (along point) member value := by
  apply (stalkAsFiber family (along point)).injective
  unfold liftStalk
  rw [Equiv.trans_apply]
  refine ((stalkAsFiber family (along point)).apply_symm_apply _).trans ?_
  apply Subtype.ext
  exact TopCat.stalkToFiber_germ (liftCondition along (GermProjection family))
    ((Opens.map along).obj region) point member ((germLift along family).app (op region) value)

end Laures.ABasicCourseInTopology.Chapter10
