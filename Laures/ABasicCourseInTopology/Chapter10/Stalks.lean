import Laures.ABasicCourseInTopology.Chapter10.Sections
import Mathlib.Topology.Sheaves.Skyscraper
import Mathlib.Topology.Sheaves.EtaleSpace

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter10
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set
open scoped Topology Classical
universe u
variable {X : TopCat.{u}}

abbrev p216_l20 (point : X) := OpenNhds point
abbrev NeighborhoodSite := @p216_l20

abbrev definition_10_2_1 (family : SetPresheaf X) (point : X) := family.stalk point
abbrev Stalk := @definition_10_2_1

abbrev p216_l30 (family : SetPresheaf X) (region : Opens X) (point : X)
    (member : point ∈ region) := family.germ region point member
abbrev GermAt := @p216_l30

abbrev Representative (family : SetPresheaf X) (point : X) :=
  Σ region : NeighborhoodSite point, Sections family region.1

def represent (family : SetPresheaf X) (point : X) (data : Representative family point) :
    Stalk family point := family.germ _ point data.1.2 data.2

theorem p216_l27 (family : SetPresheaf X) (point : X)
    (left right : Representative family point) :
    represent family point left = represent family point right ↔
      ∃ (smaller : Opens X) (_ : point ∈ smaller) (first : smaller ⟶ left.1.1)
        (second : smaller ⟶ right.1.1),
        family.map first.op left.2 = family.map second.op right.2 := by
  constructor
  · exact family.germ_eq point _ _ _ _
  · rintro ⟨smaller, inside, first, second, agree⟩
    exact family.germ_ext smaller inside first second agree
abbrev GermEqualityOnSmallerOpen := @p216_l27

def p216_l23 (family : SetPresheaf X) (point : X) :
    Quotient (Setoid.ker (represent family point)) ≃ Stalk family point :=
  Setoid.quotientKerEquivOfSurjective _ (fun germ => by
    obtain ⟨region, member, value, equality⟩ := family.exists_germ_eq germ
    exact ⟨⟨⟨region, member⟩, value⟩, equality⟩)
abbrev StalkAsQuotient := @p216_l23

lemma commonOpen {point : X} (first second : OpenNhds point)
    {target : Type u} [TopologicalSpace target]
    (left : first.1 → target) (leftContinuous : Continuous left)
    (right : second.1 → target) (rightContinuous : Continuous right)
    {zone : Set target} (openZone : IsOpen zone)
    (leftInside : left ⟨point, first.2⟩ ∈ zone) (rightInside : right ⟨point, second.2⟩ ∈ zone) :
    ∃ (patch : OpenNhds point) (leftInclusion : patch ⟶ first)
      (rightInclusion : patch ⟶ second), ∀ test : patch.1,
        left (leftInclusion test : first.1) ∈ zone ∧ right (rightInclusion test : second.1) ∈ zone := by
  let west : Opens X := ⟨Subtype.val '' (left ⁻¹' zone),
    first.1.isOpenEmbedding'.isOpenMap _ (openZone.preimage leftContinuous)⟩
  let east : Opens X := ⟨Subtype.val '' (right ⁻¹' zone),
    second.1.isOpenEmbedding'.isOpenMap _ (openZone.preimage rightContinuous)⟩
  have toLeft : west ≤ first.1 := by rintro _ ⟨test, _, rfl⟩; exact test.property
  have toRight : east ≤ second.1 := by rintro _ ⟨test, _, rfl⟩; exact test.property
  refine ⟨⟨west ⊓ east, ⟨⟨point, first.2⟩, leftInside, rfl⟩,
    ⟨⟨point, second.2⟩, rightInside, rfl⟩⟩,
    homOfLE (inf_le_left.trans toLeft), homOfLE (inf_le_right.trans toRight), ?_⟩
  intro test
  obtain ⟨leftPoint, inLeft, leftEq⟩ := test.property.1
  obtain ⟨rightPoint, inRight, rightEq⟩ := test.property.2
  constructor
  · have eq : leftPoint = (⟨test.val, toLeft test.property.1⟩ : first.1) := Subtype.ext leftEq
    rw [eq] at inLeft
    exact inLeft
  · have eq : rightPoint = (⟨test.val, toRight test.property.2⟩ : second.1) := Subtype.ext rightEq
    rw [eq] at inRight
    exact inRight

def example_10_2_2_locallyConstant (labels : Type u) [TopologicalSpace labels]
    [DiscreteTopology labels] (point : X) :
    Stalk (LocallyConstantSheaf X labels).presheaf point ≃ labels := by
  let condition := TopCat.continuousLocal X labels
  refine Equiv.ofBijective (TopCat.stalkToFiber condition point) ⟨?_, ?_⟩
  · apply TopCat.stalkToFiber_injective
    intro first second left continuousLeft right continuousRight equal
    obtain ⟨patch, toLeft, toRight, inside⟩ := commonOpen first second left continuousLeft
      right continuousRight (isOpen_discrete {left ⟨point, first.2⟩}) rfl equal.symm
    exact ⟨patch, toLeft, toRight, fun test =>
      Eq.trans (mem_singleton_iff.mp (inside test).1) (mem_singleton_iff.mp (inside test).2).symm⟩
  · exact TopCat.stalkToFiber_surjective condition point fun value =>
      ⟨⊤, fun _ => value, continuous_const, rfl⟩
abbrev EvaluateLocallyConstantGerm := @example_10_2_2_locallyConstant

abbrev example_10_2_2_real {space : TopCat.{0}} (point : space) :
    Stalk (ContinuousRealPresheaf space) point ⟶ ℝ :=
  TopCat.stalkToFiber (TopCat.continuousLocal space ℝ) point
abbrev EvaluateRealGerm := @example_10_2_2_real

theorem p217_l04 : ¬ Function.Injective (EvaluateRealGerm (space := TopCat.of ℝ) 0) := by
  let family := ContinuousRealPresheaf (TopCat.of ℝ)
  let identity : Sections family ⊤ := ⟨Subtype.val, continuous_subtype_val⟩
  let zero : Sections family ⊤ := ⟨fun _ => 0, continuous_const⟩
  intro injective
  have coincide : family.germ ⊤ 0 trivial identity = family.germ ⊤ 0 trivial zero :=
    injective ((TopCat.stalkToFiber_germ (TopCat.continuousLocal (TopCat.of ℝ) ℝ)
      ⊤ 0 trivial identity).trans
        (TopCat.stalkToFiber_germ (TopCat.continuousLocal (TopCat.of ℝ) ℝ) ⊤ 0 trivial zero).symm)
  obtain ⟨region, member, _, _, equal⟩ :=
    family.germ_eq (U := ⊤) (V := ⊤) 0 trivial trivial identity zero coincide
  have vanishes (point : region) : (point.val : ℝ) = 0 :=
    congrArg (fun value : Sections family region => value.val point) equal
  obtain ⟨point, inside, nonzero⟩ := Filter.Eventually.exists
    ((region.isOpen.eventually_mem member).filter_mono nhdsWithin_le_nhds |>.and
      (show ∀ᶠ point : ℝ in 𝓝[≠] 0, point ≠ 0 from self_mem_nhdsWithin))
  exact nonzero (vanishes ⟨point, inside⟩)
abbrev DistinctContinuousGermsWithSameValue := p217_l04

abbrev example_10_2_3 (support : X) (labels : Type u) : SetSheaf X :=
  skyscraperSheaf support labels
abbrev Skyscraper := @example_10_2_3

def p217_l14 (support : X) (labels : Type u) :
    Stalk (Skyscraper support labels).presheaf support ≅ labels :=
  skyscraperPresheafStalkOfSpecializes support labels (specializes_iff_forall_open.mpr
    fun _ _ member => member)
abbrev SkyscraperAtSupport := @p217_l14

-- `specialization` goes from the support to the point because of Errata Laures-034.
def p217_l15_corrected (support : X) (labels : Type u) {point : X}
    (specialization : support ⤳ point) :
    Stalk (Skyscraper support labels).presheaf point ≅ labels :=
  skyscraperPresheafStalkOfSpecializes support labels specialization
abbrev SkyscraperOnClosure := @p217_l15_corrected

-- `outside` excludes the closure of the support because of Errata Laures-034.
def p217_l17_corrected (support : X) (labels : Type u) {point : X}
    (outside : ¬ support ⤳ point) :
    Unique (Stalk (Skyscraper support labels).presheaf point) :=
  Types.isTerminalEquivUnique _ (skyscraperPresheafStalkOfNotSpecializesIsTerminal
    support labels outside)
abbrev SkyscraperOffClosure := @p217_l17_corrected

theorem p217_l16 [T2Space X] (support point : X) : support ⤳ point ↔ support = point :=
  specializes_iff_eq
abbrev HausdorffSkyscraperSupport := @p217_l16

theorem p217_l15_counterexample :
    (True ⤳ False) ∧ ¬ (False ⤳ True) ∧
    ¬ Nonempty (Stalk (Skyscraper (X := TopCat.of Prop) False Bool).presheaf True ≃ Bool) ∧
    ¬ Subsingleton (Stalk (Skyscraper (X := TopCat.of Prop) True Bool).presheaf False) := by
  have forward : True ⤳ False := by
    rw [specializes_iff_forall_open]
    intro region openRegion
    change GenerateOpen {{True}} region at openRegion
    induction openRegion with
    | basic generated generator =>
      obtain rfl : generated = {True} := generator
      exact fun _ => rfl
    | univ => exact fun _ => trivial
    | inter _ _ _ _ left right => exact fun member => ⟨left member.1, right member.2⟩
    | sUnion _ _ step =>
      rintro ⟨part, withinUnion, member⟩
      exact ⟨part, withinUnion, step part withinUnion member⟩
  have reverse : ¬ (False ⤳ True) := by
    intro specializes
    have impossible : False = True :=
      specializes.mem_open (s := {True}) (GenerateOpen.basic _ rfl) rfl
    exact impossible.symm.mp trivial
  refine ⟨forward, reverse, ?_, ?_⟩
  · letI := SkyscraperOffClosure (X := TopCat.of Prop) False Bool reverse
    rintro ⟨equivalence⟩
    exact Bool.false_ne_true (equivalence.symm.injective (Subsingleton.elim _ _))
  · intro singleton
    let equivalence := (SkyscraperOnClosure (X := TopCat.of Prop) True Bool forward).toEquiv
    exact Bool.false_ne_true (equivalence.symm.injective (singleton.elim _ _))
abbrev SierpinskiReversesSkyscraperTest := p217_l15_counterexample

end Laures.ABasicCourseInTopology.Chapter10
