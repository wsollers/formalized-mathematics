import Laures.ABasicCourseInTopology.Chapter10.Stalks

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter10
open CategoryTheory TopologicalSpace Opposite Set Topology
open scoped Topology
universe u
variable {X : TopCat.{u}} {family target : SetPresheaf X} {region : Opens X}

abbrev definition_10_2_4 (family : SetPresheaf X) := family.EtaleSpace
abbrev EtaleSpace := @definition_10_2_4

def p217_l21 (family : SetPresheaf X) : EtaleSpace family ≃ Σ point : X, Stalk family point where
  toFun germ := ⟨germ.base, germ.germ⟩
  invFun pair := ⟨pair.1, pair.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
abbrev TotalSetOfStalks := @p217_l21

def p217_l25 (family : SetPresheaf X) : TopCat.of (EtaleSpace family) ⟶ X :=
  TopCat.ofHom ⟨TopCat.Presheaf.EtaleSpace.base,
    TopCat.Presheaf.EtaleSpace.continuous_base family⟩
abbrev GermProjection := @p217_l25

def p217_l28 (family : SetPresheaf X) {region : Opens X} (value : Sections family region)
    (point : region) : EtaleSpace family := ⟨point, family.germ region point point.property value⟩
abbrev GermSection := @p217_l28

theorem p217_l29 (value : Sections family region) (point : region) :
    GermProjection family (GermSection family value point) = point.val := rfl
abbrev GermSectionOverBase := @p217_l29

theorem p217_l31 (value : Sections family region) : Continuous (GermSection family value) := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨other, comparison, rfl⟩
  apply isOpen_iff_mem_nhds.mpr
  rintro point ⟨inside, agree⟩
  change point.val ∈ other at inside
  change family.germ region point.val point.property value =
    family.germ other point.val inside comparison at agree
  obtain ⟨patch, member, toRegion, toOther, same⟩ :=
    family.germ_eq (U := region) (V := other) point.val point.property inside value comparison agree
  filter_upwards [(patch.isOpen.preimage continuous_subtype_val).mem_nhds member] with test inPatch
  exact ⟨toOther.le inPatch, family.germ_ext patch inPatch toRegion toOther same⟩
abbrev GermSectionContinuous := @p217_l31

theorem p217_l37 (value : Sections family region) :
    IsOpen (Set.range (GermSection family value)) := by
  have description : Set.range (GermSection family value) =
      {germ | ∃ member, germ.germ = family.germ region germ.base member value} := by
    ext germ
    constructor
    · rintro ⟨point, rfl⟩
      exact ⟨point.property, rfl⟩
    · rcases germ with ⟨point, element⟩
      rintro ⟨inside, equality⟩
      exact ⟨⟨point, inside⟩, congrArg (TopCat.Presheaf.EtaleSpace.mk point) equality.symm⟩
  rw [description]
  exact GenerateOpen.basic _ ⟨region, value, rfl⟩
abbrev GermImageOpen := @p217_l37

def p217_l40 (value : Sections family region) :
    Set.range (GermSection family value) ≃ₜ region := by
  have inside (germ : Set.range (GermSection family value)) : germ.val.base ∈ region := by
    obtain ⟨_,point,rfl⟩ := germ
    exact point.property
  exact {
    toFun := fun germ => ⟨germ.val.base, inside germ⟩
    invFun := Set.rangeFactorization (GermSection family value)
    left_inv := by rintro ⟨_, point, rfl⟩; rfl
    right_inv := fun _ => rfl
    continuous_toFun := ((GermProjection family).hom.continuous.comp continuous_subtype_val).subtype_mk inside
    continuous_invFun := (GermSectionContinuous value).rangeFactorization }
abbrev GermImageChart := @p217_l40

lemma germEmbedding (value : Sections family region) : IsOpenEmbedding (GermSection family value) :=
  (GermImageOpen value).isOpenEmbedding_subtypeVal.comp (GermImageChart value).symm.isOpenEmbedding

lemma germ_induction {predicate : EtaleSpace family → Prop}
    (basic : ∀ (region : Opens X) (value : Sections family region) (point : region),
      predicate (GermSection family value point)) (germ : EtaleSpace family) : predicate germ := by
  obtain ⟨point, element⟩ := germ
  obtain ⟨region, member, value, rfl⟩ := family.exists_germ_eq element
  exact basic region value ⟨point, member⟩

theorem p217_l30 (subset : Set (EtaleSpace family)) : IsOpen subset ↔
    ∀ (region : Opens X) (value : Sections family region),
      IsOpen (GermSection family value ⁻¹' subset) := by
  refine ⟨fun openSubset _ value => openSubset.preimage (GermSectionContinuous value), ?_⟩
  intro openPreimages
  apply isOpen_iff_mem_nhds.mpr
  intro germ
  induction germ using germ_induction with
  | basic region value point =>
    intro member
    exact Filter.mem_of_superset
      (((germEmbedding value).isOpenMap _ (openPreimages region value)).mem_nhds
        ⟨point, member, rfl⟩) (image_preimage_subset _ _)
abbrev FinalTopologyForSections := @p217_l30

lemma continuousFromGerms {Z : Type*} [TopologicalSpace Z] {map : EtaleSpace family → Z}
    (localMaps : ∀ (region : Opens X) (value : Sections family region),
      Continuous (map ∘ GermSection family value)) : Continuous map :=
  continuous_def.mpr fun subset openSubset => (FinalTopologyForSections _).mpr fun region value =>
    openSubset.preimage (localMaps region value)

theorem theorem_10_2_5 (family : SetPresheaf X) : IsLocalHomeomorph (GermProjection family) := by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro germ
  induction germ using germ_induction with
  | basic region value point =>
    exact ⟨_, (GermImageOpen value).mem_nhds ⟨point, rfl⟩,
      region.isOpenEmbedding'.comp (GermImageChart value).isOpenEmbedding⟩
abbrev GermProjectionLocalHomeomorphism := @theorem_10_2_5

def mapGerms (arrow : family ⟶ target) (germ : EtaleSpace family) : EtaleSpace target :=
  ⟨germ.base, (TopCat.Presheaf.stalkFunctor (Type u) germ.base).map arrow germ.germ⟩

lemma mapGerms_section (arrow : family ⟶ target) (value : Sections family region) (point : region) :
    mapGerms arrow (GermSection family value point) =
      GermSection target (arrow.app (op region) value) point :=
  congrArg (TopCat.Presheaf.EtaleSpace.mk point.val)
    (TopCat.Presheaf.stalkFunctor_map_germ_apply region point point.property arrow value)

def germSpaces (X : TopCat.{u}) : SetPresheaf X ⥤ Over X where
  obj family := Over.mk (GermProjection family)
  map arrow := Over.homMk (TopCat.ofHom ⟨mapGerms arrow, by
    apply continuousFromGerms
    intro region value
    rw [show mapGerms arrow ∘ GermSection _ value =
      GermSection _ (arrow.app (op region) value) from funext (mapGerms_section arrow value)]
    exact GermSectionContinuous _⟩) rfl
  map_id family := by
    apply Over.OverMorphism.ext
    ext germ
    change mapGerms (𝟙 family) germ = germ
    simp [mapGerms]
    rfl
  map_comp first second := by
    apply Over.OverMorphism.ext
    ext germ
    change mapGerms (first ≫ second) germ = mapGerms second (mapGerms first germ)
    simp [mapGerms]
    rfl

def localProjections (X : TopCat.{u}) : ObjectProperty (Over X) :=
  fun space => IsLocalHomeomorph space.hom

abbrev p218_l07 (X : TopCat.{u}) := (localProjections X).FullSubcategory
abbrev EtaleOver := p218_l07

def p218_l04 (X : TopCat.{u}) : SetPresheaf X ⥤ EtaleOver X :=
  (localProjections X).lift (germSpaces X) (GermProjectionLocalHomeomorphism)
abbrev EtaleFunctor := p218_l04

-- The two sections agree only near the chosen point because of Errata Laures-035.
theorem p218_l24_corrected (sectionMap : region → EtaleSpace family)
    (continuous : Continuous sectionMap) (point : region) {patch : Opens X}
    (inside : (sectionMap point).base ∈ patch) (representative : Sections family patch)
    (represents : family.germ patch (sectionMap point).base inside representative =
      (sectionMap point).germ) :
    ∀ᶠ test in 𝓝 point, ∃ member : (sectionMap test).base ∈ patch,
      (sectionMap test).germ =
        family.germ patch (sectionMap test).base member representative :=
  (continuous.tendsto point).eventually
    ((sectionMap point).eventually_nhds inside representative represents)
abbrev ShrinkToRepresentativeNeighborhood := @p218_l24_corrected

theorem p218_l24_counterexample :
    ∃ (family : SetSheaf (TopCat.of Bool)) (first second : Sections family.presheaf ⊤),
      family.presheaf.germ ⊤ false trivial first = family.presheaf.germ ⊤ false trivial second ∧
      family.presheaf.germ ⊤ true trivial first ≠ family.presheaf.germ ⊤ true trivial second := by
  let family := LocallyConstantSheaf (TopCat.of Bool) Bool
  let first : Sections family.presheaf ⊤ := ⟨fun _ => false, continuous_const⟩
  let second : Sections family.presheaf ⊤ := ⟨Subtype.val, continuous_subtype_val⟩
  let condition := TopCat.continuousLocal (TopCat.of Bool) Bool
  refine ⟨family, first, second, ?_, ?_⟩
  · apply (EvaluateLocallyConstantGerm Bool (X := TopCat.of Bool) false).injective
    exact (TopCat.stalkToFiber_germ condition ⊤ false trivial first).trans
      (TopCat.stalkToFiber_germ condition ⊤ false trivial second).symm
  · intro equality
    exact Bool.false_ne_true ((TopCat.stalkToFiber_germ condition ⊤ true trivial first).symm.trans
      ((congrArg (TopCat.stalkToFiber condition true) equality).trans
        (TopCat.stalkToFiber_germ condition ⊤ true trivial second)))
abbrev GermAgreementNeedNotFillDomain := p218_l24_counterexample

end Laures.ABasicCourseInTopology.Chapter10
