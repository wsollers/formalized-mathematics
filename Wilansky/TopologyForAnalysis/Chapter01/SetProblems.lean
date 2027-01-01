import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Logic.Equiv.Fin.Basic
import Wilansky.TopologyForAnalysis.Chapter01.Conventions

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter01
open Function Set
variable {X Y Z Index : Type*}

abbrev p024_l14 (first : X → Y) (second : Y → Z) := second ∘ first
abbrev Composition := @p024_l14

theorem p024_l17 (map : X → Y) : Bijective map ↔
    ∃ inverse : Y → X, inverse ∘ map = id ∧ map ∘ inverse = id := by
  rw [bijective_iff_has_inverse]
  exact ⟨fun ⟨inverse, left, right⟩ => ⟨inverse, funext left, funext right⟩,
    fun ⟨inverse, left, right⟩ => ⟨inverse, congrFun left, congrFun right⟩⟩
abbrev TwoSidedInverse := @p024_l17

theorem problem_1_1_1 (first : X ≃ Y) (second : Y ≃ Z) :
    (first.trans second).symm = second.symm.trans first.symm := rfl
abbrev InvertComposition := @problem_1_1_1

theorem problem_1_1_2_a (map : X → Y) (family : Index → Set X) :
    (map '' ⋃ i, family i) = ⋃ i, map '' family i := image_iUnion
abbrev ImageOfUnion := @problem_1_1_2_a

theorem problem_1_1_2_b (map : X → Y) (family : Index → Set X) :
    (map '' ⋂ i, family i) ⊆ ⋂ i, map '' family i := image_iInter_subset family map
abbrev ImageOfIntersectionInclusion := @problem_1_1_2_b

theorem problem_1_1_2_c_counterexample :
    ∃ (map : Unit → Bool) (family : Empty → Set Unit), Injective map ∧
      (map '' ⋂ i, family i) ≠ ⋂ i, map '' family i := by
  refine ⟨fun _ => false, fun _ => ∅, fun _ _ _ => Subsingleton.elim _ _, ?_⟩
  intro equal
  have belongs : true ∈ (fun _ : Unit => false) '' (⋂ _ : Empty, (∅ : Set Unit)) := by
    rw [equal]
    exact mem_iInter.mpr fun i => i.elim
  obtain ⟨_, _, impossible⟩ := belongs
  cases impossible
abbrev EmptyIntersectionImageFailure := problem_1_1_2_c_counterexample

-- `[Nonempty Index]` added because of Errata Wilansky-001.
theorem problem_1_1_2_c_corrected [Nonempty Index] {map : X → Y}
    (injective : Injective map) (family : Index → Set X) :
    (map '' ⋂ i, family i) = ⋂ i, map '' family i :=
  InjOn.image_iInter_eq (s := family) injective.injOn
abbrev InjectiveImageOfInhabitedIntersection := @problem_1_1_2_c_corrected

theorem problem_1_1_2_c_two :
    ∃ (map : Bool → Unit) (family : Bool → Set Bool),
      (map '' ⋂ i, family i) ≠ ⋂ i, map '' family i := by
  refine ⟨fun _ => (), fun i => {i}, ?_⟩
  intro equal
  have belongs : () ∈ (fun _ : Bool => ()) '' (⋂ i : Bool, ({i} : Set Bool)) := by
    rw [equal]
    exact mem_iInter.mpr fun i => ⟨i, rfl, rfl⟩
  obtain ⟨point, common, _⟩ := belongs
  have atFalse : point = false := mem_iInter.mp common false
  have atTrue : point = true := mem_iInter.mp common true
  exact Bool.false_ne_true (atFalse.symm.trans atTrue)
abbrev TwoSetImageFailure := problem_1_1_2_c_two

theorem problem_1_1_2_d {map : X → Y} (injective : Injective map) (members : Set X) :
    map '' membersᶜ ⊆ (map '' members)ᶜ := image_compl_subset injective
abbrev InjectiveComplementImage := @problem_1_1_2_d

theorem problem_1_1_2_e {map : X → Y} (onto : Surjective map) (members : Set X) :
    (map '' members)ᶜ ⊆ map '' membersᶜ := subset_image_compl onto
abbrev SurjectiveComplementImage := @problem_1_1_2_e

theorem problem_1_1_2_f_injective :
    ∃ (map : Bool → Unit) (members : Set Bool), ¬map '' membersᶜ ⊆ (map '' members)ᶜ := by
  refine ⟨fun _ => (), {false}, fun included => ?_⟩
  exact included ⟨true, by simp, rfl⟩ ⟨false, rfl, rfl⟩
abbrev ComplementImageNeedsInjectivity := problem_1_1_2_f_injective

theorem problem_1_1_2_f_onto :
    ∃ (map : Unit → Bool) (members : Set Unit), ¬(map '' members)ᶜ ⊆ map '' membersᶜ := by
  refine ⟨fun _ => false, ∅, fun included => ?_⟩
  have outside : true ∈ ((fun _ : Unit => false) '' (∅ : Set Unit))ᶜ := by simp
  obtain ⟨_, _, impossible⟩ := included outside
  cases impossible
abbrev ComplementImageNeedsSurjectivity := problem_1_1_2_f_onto

theorem problem_1_1_3_union (map : X → Y) (family : Index → Set Y) :
    (map ⁻¹' ⋃ i, family i) = ⋃ i, map ⁻¹' family i := preimage_iUnion
abbrev PreimageOfUnion := @problem_1_1_3_union

theorem problem_1_1_3_intersection (map : X → Y) (family : Index → Set Y) :
    (map ⁻¹' ⋂ i, family i) = ⋂ i, map ⁻¹' family i := preimage_iInter
abbrev PreimageOfIntersection := @problem_1_1_3_intersection

theorem problem_1_1_3_complement (map : X → Y) (target : Set Y) :
    map ⁻¹' targetᶜ = (map ⁻¹' target)ᶜ := preimage_compl
abbrev PreimageOfComplement := @problem_1_1_3_complement

theorem problem_1_1_4_intersection {small large : Set (Set X)} (included : small ⊆ large) :
    ⋂₀ large ⊆ ⋂₀ small := sInter_subset_sInter included
abbrev FamilyIntersectionAntitone := @problem_1_1_4_intersection

theorem problem_1_1_4_union {small large : Set (Set X)} (included : small ⊆ large) :
    ⋃₀ small ⊆ ⋃₀ large := sUnion_subset_sUnion included
abbrev FamilyUnionMonotone := @problem_1_1_4_union

theorem problem_1_1_5_image (map : X → Y) (target : Set Y) :
    map '' (map ⁻¹' target) ⊆ target := image_preimage_subset map target
abbrev ImageAfterPreimage := @problem_1_1_5_image

theorem problem_1_1_5_preimage (map : X → Y) (members : Set X) :
    members ⊆ map ⁻¹' (map '' members) := subset_preimage_image map members
abbrev PreimageAfterImage := @problem_1_1_5_preimage

theorem problem_1_1_5_disjoint (map : X → Y) (target : Set Y) :
    Disjoint (map '' (map ⁻¹' target)ᶜ) target := by
  apply disjoint_left.mpr
  rintro _ ⟨point, outside, rfl⟩ inside
  exact outside inside
abbrev OutsidePreimageAvoidsTarget := @problem_1_1_5_disjoint

theorem problem_1_1_6_image (map : X → Y) :
    (∀ target, map '' (map ⁻¹' target) = target) ↔ Surjective map := by
  constructor
  · intro equal value
    have belongs : value ∈ map '' (map ⁻¹' {value}) := by rw [equal]; exact rfl
    obtain ⟨point, _, mapsTo⟩ := belongs
    exact ⟨point, mapsTo⟩
  · exact fun onto target => image_preimage_eq target onto
abbrev ImageAfterPreimageExact := @problem_1_1_6_image

theorem problem_1_1_6_preimage (map : X → Y) :
    (∀ members, map ⁻¹' (map '' members) = members) ↔ Injective map := by
  constructor
  · intro equal x y same
    have belongs : x ∈ map ⁻¹' (map '' {y}) := ⟨y, rfl, same.symm⟩
    rw [equal] at belongs
    exact mem_singleton_iff.mp belongs
  · exact fun injective members => preimage_image_eq members injective
abbrev PreimageAfterImageExact := @problem_1_1_6_preimage

abbrev p024_l52 (X Y : Type*) := X × Y
abbrev OrderedPairs := p024_l52

def problem_1_1_7 : EuclideanSpace ℝ (Fin 2) ≃ ℝ × ℝ :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).trans (finTwoArrowEquiv ℝ)
abbrev PlaneCoordinates := problem_1_1_7

theorem problem_1_1_8 (left right : Set X) : leftᶜ ⊆ rightᶜ ↔ right ⊆ left :=
  compl_subset_compl
abbrev ComplementInclusionCriterion := @problem_1_1_8

theorem problem_1_1_9_union (family : Index → Set X) :
    (⋃ i, family i)ᶜ = ⋂ i, (family i)ᶜ := compl_iUnion family
abbrev DeMorganUnion := @problem_1_1_9_union

theorem problem_1_1_9_intersection (family : Index → Set X) :
    (⋂ i, family i)ᶜ = ⋃ i, (family i)ᶜ := compl_iInter family
abbrev DeMorganIntersection := @problem_1_1_9_intersection

theorem problem_1_1_10 (map : X → X) {source target : Set X}
    (separate : Disjoint source target) :
    let crossing := source ∩ map ⁻¹' target
    Disjoint (map '' crossing) crossing := by
  dsimp only
  apply disjoint_left.mpr
  rintro _ ⟨x, fromSource, rfl⟩ inCrossing
  exact disjoint_left.mp separate inCrossing.1 fromSource.2
abbrev CrossingAvoidsItsImage := @problem_1_1_10

theorem p024_l68 (map : X → Y) (back : Y → X) :
    (LeftInverse back map ↔ back ∘ map = id) ∧
    (RightInverse map back ↔ back ∘ map = id) :=
  ⟨⟨fun law => funext law, fun equal => congrFun equal⟩,
   ⟨fun law => funext law, fun equal => congrFun equal⟩⟩
abbrev OneSidedInverseLaws := @p024_l68

theorem problem_1_1_11_left (map : X → Y) (back : Y → X) :
    HasLeftInverse map ↔ Injective map := by
  by_cases inhabited : Nonempty X
  · letI := inhabited
    exact injective_iff_hasLeftInverse.symm
  · exact ⟨fun inverse => inverse.injective,
      fun _ => ⟨back, fun x => (inhabited ⟨x⟩).elim⟩⟩
abbrev LeftInverseGivenReturnMap := @problem_1_1_11_left

theorem problem_1_1_11_right (map : X → Y) :
    HasRightInverse map ↔ Surjective map := surjective_iff_hasRightInverse.symm
abbrev RightInverseCriterion := @problem_1_1_11_right

end Wilansky.TopologyForAnalysis.Chapter01
