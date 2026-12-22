import Laures.ABasicCourseInTopology.Chapter10.Pullback
import Laures.ABasicCourseInTopology.Chapter09.Circle

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter10
open CategoryTheory TopologicalSpace Opposite Topology

namespace Squaring

abbrev circle := TopCat.of Circle
abbrev square : circle ⟶ circle := TopCat.ofHom (Chapter06.PowerMap 2)
abbrev functions : SetSheaf circle :=
  TopCat.subsheafToTypes (TopCat.continuousLocal circle ℝ)
abbrev pushed := ((directImage square).obj functions).presheaf
abbrev pulled := (GeometricPullback square).obj functions

structure RootChart where
  region : Opens circle
  frame : Bundle.Trivialization Bool (Chapter06.PowerMap 2)
  inside : (region : Set Circle) ⊆ frame.baseSet

abbrev BranchValues (chart : RootChart) := Bool → C(chart.region, ℝ)

def split (chart : RootChart) : Sections pushed chart.region ≃ BranchValues chart := by
  let coordinates := chart.frame.preimageHomeomorph chart.inside
  refine
    { toFun := fun value label => ⟨fun point => value.val (coordinates.symm (point, label)),
        value.property.comp (coordinates.symm.continuous.comp
          (continuous_id.prodMk continuous_const))⟩
      invFun := fun branches => ⟨fun root =>
        branches (coordinates root).2 (coordinates root).1, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · exact (show Continuous (fun pair : chart.region × Bool => branches pair.2 pair.1) from
      continuous_prod_of_discrete_right.mpr fun label => (branches label).continuous).comp
        coordinates.continuous
  · intro value
    apply Subtype.ext
    funext root
    exact congrArg value.val (coordinates.symm_apply_apply root)
  · intro branches
    funext label
    apply ContinuousMap.ext
    intro point
    exact congrArg (fun pair : chart.region × Bool => branches pair.2 pair.1)
      (coordinates.apply_symm_apply (point, label))

def refineChart (region : Opens circle) (point : region) :
    Σ chart : RootChart, {inside : chart.region ≤ region // point.val ∈ chart.region} := by
  let frame := (Chapter09.LocalSquareRootCharts point.val).choose
  let domain : Opens circle := ⟨frame.baseSet, frame.open_baseSet⟩
  exact ⟨⟨region ⊓ domain, frame, inf_le_right⟩, inf_le_left, point.property,
    (Chapter09.LocalSquareRootCharts point.val).choose_spec⟩

abbrev PairAtlas := Σ chart : RootChart, Σ _ : BranchValues chart, chart.region

def pairGerm (data : PairAtlas) : EtaleSpace pushed :=
  GermSection pushed ((split data.1).symm data.2.1) data.2.2

lemma pairQuotient : IsQuotientMap pairGerm := by
  have openMap : IsOpenMap pairGerm :=
    isOpenMap_sigma.mpr fun chart => isOpenMap_sigma.mpr fun branches =>
      (germEmbedding ((split chart).symm branches)).isOpenMap
  have continuous : Continuous pairGerm :=
    continuous_sigma_iff.mpr fun chart => continuous_sigma_iff.mpr fun branches =>
      GermSectionContinuous ((split chart).symm branches)
  apply openMap.isQuotientMap continuous
  intro germ
  induction germ using germ_induction with
  | basic region value point =>
    obtain ⟨chart, inside, member⟩ := refineChart region point
    let localValue := RestrictSection pushed inside value
    refine ⟨⟨chart, split chart localValue, ⟨point, member⟩⟩, ?_⟩
    change GermSection pushed ((split chart).symm (split chart localValue)) _ = _
    rw [Equiv.symm_apply_apply]
    exact congrArg (TopCat.Presheaf.EtaleSpace.mk point.val)
      (pushed.germ_res_apply (homOfLE inside) point.val member value)

lemma pairsAgree (first second : RootChart) (left : BranchValues first)
    (right : BranchValues second) (point : Circle)
    (west : point ∈ first.region) (east : point ∈ second.region) :
    pairGerm ⟨first, left, ⟨point, west⟩⟩ = pairGerm ⟨second, right, ⟨point, east⟩⟩ ↔
      ∃ (patch : Opens circle) (_ : point ∈ patch) (toWest : patch ⟶ first.region)
        (toEast : patch ⟶ second.region),
        pushed.map toWest.op ((split first).symm left) =
          pushed.map toEast.op ((split second).symm right) := by
  rw [← GermEqualityOnSmallerOpen pushed point
    ⟨⟨first.region, west⟩, (split first).symm left⟩
    ⟨⟨second.region, east⟩, (split second).symm right⟩]
  constructor
  · intro equality
    exact eq_of_heq (TopCat.Presheaf.EtaleSpace.mk.inj equality).2
  · exact congrArg (TopCat.Presheaf.EtaleSpace.mk (F := pushed) point)

def composeSquare : functions.presheaf ⟶ pushed where
  app _ := ↾fun value =>
    ⟨fun root => value.val ⟨square root.val, root.property⟩,
      value.property.comp ((square.hom.continuous.comp continuous_subtype_val).subtype_mk _)⟩
  naturality := by intros; rfl

lemma squareLocal : IsLocalHomeomorph square :=
  (Chapter08.CirclePowerCover 2).isLocalHomeomorph

end Squaring

open Squaring

def exercise_10_3_169_direct (region : Opens circle) :
    Sections pushed region ≃ C(square ⁻¹' (region : Set Circle), ℝ) where
  toFun value := ⟨value.val, value.property⟩
  invFun value := ⟨value, value.continuous⟩
  left_inv _ := rfl
  right_inv _ := rfl
abbrev SquareDirectImageOnRootSets := exercise_10_3_169_direct

def exercise_10_3_169_directSpace :
    Quotient (Setoid.ker pairGerm) ≃ₜ EtaleSpace pushed :=
  IsQuotientMap.homeomorph (f := (⟨pairGerm,pairQuotient.continuous⟩ : C(PairAtlas,EtaleSpace pushed)))
    pairQuotient
abbrev SquareDirectImageSpaceByRootPairs := exercise_10_3_169_directSpace

def exercise_10_3_169_inverse : pulled ≅ functions := by
  refine ((comparePullbacks square).app functions).symm ≪≫
    pullbackByGerms square functions functions composeSquare ?_
  intro root onGerms generated
  let family := functions.presheaf
  constructor
  · intro first second equality
    obtain ⟨west, inWest, left, rfl⟩ := family.exists_germ_eq first
    obtain ⟨east, inEast, right, rfl⟩ := family.exists_germ_eq second
    rw [generated, generated] at equality
    obtain ⟨patch, member, toWest, toEast, agree⟩ :=
      family.germ_eq root _ _ _ _ equality
    let image : Opens circle := ⟨square '' (patch : Set Circle), squareLocal.isOpenMap _ patch.isOpen⟩
    have insideWest : image ≤ west := by rintro _ ⟨_, inside, rfl⟩; exact toWest.le inside
    have insideEast : image ≤ east := by rintro _ ⟨_, inside, rfl⟩; exact toEast.le inside
    apply family.germ_ext image ⟨root, member, rfl⟩ (homOfLE insideWest) (homOfLE insideEast)
    apply Subtype.ext
    funext point
    rcases point with ⟨_, test, inside, rfl⟩
    exact congrArg (fun value : Sections family patch => value.val ⟨test, inside⟩) agree
  · intro germ
    obtain ⟨region, member, value, rfl⟩ := family.exists_germ_eq germ
    let branch := squareLocal.localInverseAt root
    let patch : Opens circle := region ⊓ ⟨branch.target, branch.open_target⟩
    have contains : root ∈ patch := ⟨member, squareLocal.self_mem_localInverseAt_target⟩
    let image : Opens circle := ⟨square '' (patch : Set Circle), squareLocal.isOpenMap _ patch.isOpen⟩
    have recovers (test : patch) : branch (square test.val) = test.val := by
      rw [← congrFun (squareLocal.localInverseAt_symm root)]
      exact branch.right_inv test.property.2
    have inSource : (image : Set Circle) ⊆ branch.source := by
      rintro _ ⟨test, inside, rfl⟩
      rw [← congrFun (squareLocal.localInverseAt_symm root)]
      exact branch.map_target inside.2
    have inRegion (point : image) : branch point.val ∈ region := by
      obtain ⟨_, test, inside, rfl⟩ := point
      rw [recovers ⟨test, inside⟩]
      exact inside.1
    let descended : Sections family image :=
      ⟨fun point => value.val ⟨branch point.val, inRegion point⟩, value.property.comp
        ((branch.continuousOn.comp_continuous continuous_subtype_val
          (fun point : image => inSource point.property)).subtype_mk _)⟩
    refine ⟨family.germ image (square root) ⟨root, contains, rfl⟩ descended, ?_⟩
    rw [generated]
    have inPreimage : patch ≤ (Opens.map square).obj image :=
      fun test inside => ⟨test, inside, rfl⟩
    apply family.germ_ext patch contains (homOfLE inPreimage) (homOfLE inf_le_left)
    apply Subtype.ext
    funext test
    exact congrArg value.val (Subtype.ext (recovers test))
abbrev SquarePullbackIsRealFunctions := exercise_10_3_169_inverse

def exercise_10_3_169_inverseSpace :
    (germSpaces circle).obj pulled.presheaf ≅ (germSpaces circle).obj functions.presheaf :=
  (TopCat.Sheaf.forget (Type 0) circle ⋙ germSpaces circle).mapIso SquarePullbackIsRealFunctions
abbrev SquarePullbackSpaceIsRealGerms := exercise_10_3_169_inverseSpace

end Laures.ABasicCourseInTopology.Chapter10
