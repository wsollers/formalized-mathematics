import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Prod
import Mathlib.SetTheory.ZFC.Basic

namespace OSearcoid.MetricSpaces.AppendixB

open Set
variable {X Y : Type*} {A B U : Set X}

theorem p267_l22 : ∃! A : Set X, ∀ x, x ∉ A :=
  ⟨∅, fun _ => notMem_empty _, fun _ absent => Set.eq_empty_of_forall_notMem absent⟩
abbrev UniqueEmptySet := @p267_l22

theorem p267_l23 : (∃! x, x ∈ A) ↔ ∃ x, A = {x} := by
  constructor
  · rintro ⟨x, member, unique⟩
    refine ⟨x, Set.ext fun y => ?_⟩
    rw [mem_singleton_iff]
    exact ⟨unique y, fun equal => equal.symm ▸ member⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, mem_singleton _, fun _ => mem_singleton_iff.mp⟩
abbrev SingletonCriterion := @p267_l23

/- The membership chain is untyped in the source. Use the pure set universe. -/
theorem p268_l07 (x : ZFSet) :
    x ∈ ({x} : ZFSet) ∧ ({x} : ZFSet) ∈ ({{x}} : ZFSet) ∧ x ∉ ({{x}} : ZFSet) := by
  refine ⟨ZFSet.mem_singleton.mpr rfl, ZFSet.mem_singleton.mpr rfl, fun member => ?_⟩
  have self : x ∈ x := by
    conv_rhs => rw [ZFSet.mem_singleton.mp member]
    exact ZFSet.mem_singleton.mpr rfl
  exact ZFSet.mem_irrefl x self
abbrev MembershipIsNotTransitive := @p268_l07

theorem definition_b_2_1_eq : A = B ↔ ∀ x, x ∈ A ↔ x ∈ B := Set.ext_iff
abbrev EqualityByMembership := @definition_b_2_1_eq

theorem definition_b_2_1_subset : A ⊆ B ↔ ∀ ⦃x⦄, x ∈ A → x ∈ B := Iff.rfl
abbrev InclusionByMembership := @definition_b_2_1_subset

theorem definition_b_2_1_proper : A ⊂ B ↔ A ⊆ B ∧ ∃ x ∈ B, x ∉ A :=
  ⟨fun strict => ⟨strict.1, (ssubset_iff_of_subset strict.1).mp strict⟩,
    fun witness => (ssubset_iff_of_subset witness.1).mpr witness.2⟩
abbrev ProperInclusionHasExtraMember := @definition_b_2_1_proper

theorem p268_l20 : A ⊂ B ↔ A ⊆ B ∧ A ≠ B := lt_iff_le_and_ne
abbrev StrictSubsetMeansUnequalSubset := @p268_l20

theorem p268_l22 (A : Set X) : ∅ ⊆ A := empty_subset _
abbrev EmptySetIsAlwaysIncluded := @p268_l22

abbrev definition_b_2_2 (A : Set X) := 𝒫 A
abbrev FamilyOfSubsets := @definition_b_2_2

theorem p268_l27 (finite : A.Finite) : (𝒫 A).ncard = 2 ^ A.ncard :=
  Set.ncard_powerset A finite
abbrev SizeOfFinitePowerSet := @p268_l27

theorem p268_l28 : 𝒫 (∅ : Set X) = {∅} := powerset_empty
abbrev EmptyPowerSetHasOneMember := @p268_l28

def definition_b_2_3 (family : Set (Set X)) : Prop :=
  family.Nonempty ∧ ∀ A ∈ family, ∀ B ∈ family, A ⊆ B ∨ B ⊆ A
abbrev InclusionNest {X : Type*} := @definition_b_2_3 X

def p269_l05 (family : Set (Set X)) (U : Set X) : Prop := ∀ A ∈ family, A ⊆ U
abbrev CommonAmbientSet := @p269_l05

abbrev definition_b_3_1 (U A : Set X) (_inside : A ⊆ U) := U \ A
abbrev RelativeComplement := @definition_b_3_1

theorem theorem_b_3_2 (inside : A ⊆ U) : U \ (U \ A) = A := by
  ext x
  exact ⟨fun member => Classical.byContradiction fun outside => member.2 ⟨member.1, outside⟩,
    fun member => ⟨inside member, fun excluded => excluded.2 member⟩⟩
abbrev RelativeComplementTwice := @theorem_b_3_2

theorem theorem_b_3_3 (_left : A ⊆ U) (_right : B ⊆ U) (included : A ⊆ B) :
    U \ B ⊆ U \ A :=
  fun _ member => ⟨member.1, fun inLeft => member.2 (included inLeft)⟩
abbrev ComplementReversesInclusion := @theorem_b_3_3

theorem theorem_b_3_4 (S : ZFSet) : ∃ x : ZFSet, x ∉ S := ⟨S, ZFSet.mem_irrefl S⟩
abbrev ExplicitObjectOutsideAnySet := @theorem_b_3_4

theorem p270_l15 (a b : X) : (a, b) = (b, a) ↔ a = b :=
  ⟨fun equal => congrArg Prod.fst equal, fun equal => by rw [equal]⟩
abbrev SwappedPairEquality := @p270_l15

abbrev definition_b_5_1 (A : Set X) (B : Set Y) := A ×ˢ B
abbrev CartesianProduct := @definition_b_5_1

theorem p270_l23 {B : Set Y} (empty : A = ∅ ∨ B = ∅) :
    A ×ˢ B = ∅ ∧ B ×ˢ A = ∅ := by
  rcases empty with rfl | rfl <;> simp
abbrev EmptyFactorAnnihilatesBothProducts := @p270_l23

theorem p270_l24 (left : A.Nonempty) (right : B.Nonempty) :
    A ×ˢ B = B ×ˢ A ↔ A = B := by
  obtain ⟨a, ha⟩ := left
  obtain ⟨b, hb⟩ := right
  refine ⟨fun equal => Set.Subset.antisymm ?_ ?_, fun equal => by rw [equal]⟩
  · intro x member
    have pair : (x, b) ∈ B ×ˢ A := equal ▸ (show (x, b) ∈ A ×ˢ B from ⟨member, hb⟩)
    exact pair.1
  · intro y member
    have pair : (a, y) ∈ B ×ˢ A := equal ▸ (show (a, y) ∈ A ×ˢ B from ⟨ha, member⟩)
    exact pair.2
abbrev CommutingNonemptyProductsHaveEqualFactors := @p270_l24

abbrev definition_b_5_2 (X Y : Type*) := Set (X × Y)
abbrev RelationGraph := definition_b_5_2

def definition_b_5_2_domain (graph : RelationGraph X Y) : Set X :=
  {x | ∃ y, (x, y) ∈ graph}
abbrev RelationDomain {X Y : Type*} := @definition_b_5_2_domain X Y

def definition_b_5_2_range (graph : RelationGraph X Y) : Set Y :=
  {y | ∃ x, (x, y) ∈ graph}
abbrev RelationRange {X Y : Type*} := @definition_b_5_2_range X Y

theorem p270_l36 (graph : RelationGraph X X) (S : Set X) :
    RelationDomain graph ⊆ S ∧ RelationRange graph ⊆ S ↔ graph ⊆ S ×ˢ S := by
  constructor
  · rintro ⟨domain, image⟩ ⟨x, y⟩ pair
    exact ⟨domain ⟨y, pair⟩, image ⟨x, pair⟩⟩
  · intro inside
    constructor
    · rintro x ⟨y, pair⟩
      exact (inside pair).1
    · rintro y ⟨x, pair⟩
      exact (inside pair).2
abbrev RelationOnCarrierCriterion := @p270_l36

theorem p271_l05 (relation : X → Y → Prop) (x : X) (y : Y) :
    (x, y) ∈ {pair : X × Y | relation pair.1 pair.2} ↔ relation x y := Iff.rfl
abbrev InfixRelationAsPairMembership := @p271_l05

end OSearcoid.MetricSpaces.AppendixB
