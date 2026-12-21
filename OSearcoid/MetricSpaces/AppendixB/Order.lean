import OSearcoid.MetricSpaces.AppendixB.Sets
import Mathlib.Data.PNat.Find
import Mathlib.Data.PNat.Interval
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.Bounds.Basic

namespace OSearcoid.MetricSpaces.AppendixB

open Set
variable {X : Type*}

def definition_b_6_1_transitive (before : X → X → Prop) : Prop :=
  ∀ ⦃a b c⦄, before a b → before b c → before a c
abbrev TransitiveComparison {X : Type*} := @definition_b_6_1_transitive X

def definition_b_6_1_trichotomy (before : X → X → Prop) : Prop :=
  ∀ a b, (before a b ∨ a = b ∨ before b a) ∧
    (before a b → a ≠ b ∧ ¬before b a) ∧ (before b a → a ≠ b)
abbrev ExclusiveTrichotomy {X : Type*} := @definition_b_6_1_trichotomy X

def definition_b_6_1 (before : X → X → Prop) : Prop :=
  TransitiveComparison before ∧ ExclusiveTrichotomy before
abbrev StrictTotalComparison {X : Type*} := @definition_b_6_1 X

theorem example_b_6_2 {family : Set (Set X)} (nest : InclusionNest family) :
    StrictTotalComparison (fun A B : family => A.val ⊂ B.val) := by
  refine ⟨fun _ _ _ left right => lt_trans left right, fun A B => ⟨?_, ?_, ?_⟩⟩
  · rcases nest.2 _ A.property _ B.property with forward | reverse
    · rcases lt_or_eq_of_le forward with strict | equal
      exact Or.inl strict
      exact Or.inr (Or.inl (Subtype.ext equal))
    · rcases lt_or_eq_of_le reverse with strict | equal
      exact Or.inr (Or.inr strict)
      exact Or.inr (Or.inl (Subtype.ext equal.symm))
  · exact fun strict => ⟨fun equal => strict.ne (congrArg Subtype.val equal), strict.asymm⟩
  · exact fun strict equal => strict.ne (congrArg Subtype.val equal.symm)
abbrev ProperInclusionTotallyOrdersANest := @example_b_6_2

section
variable [LinearOrder X] {S : Set X} {x y : X}

theorem definition_b_6_3_bounds (_inhabited : S.Nonempty) :
    (x ∈ lowerBounds S ↔ ∀ a ∈ S, x ≤ a) ∧
    (x ∈ upperBounds S ↔ ∀ a ∈ S, a ≤ x) :=
  ⟨⟨fun bound _ => bound, fun bound a => bound a⟩,
    ⟨fun bound _ => bound, fun bound a => bound a⟩⟩
abbrev LowerAndUpperBounds := @definition_b_6_3_bounds

theorem definition_b_6_3 (_inhabited : S.Nonempty) :
    (IsLeast S x ↔ x ∈ S ∧ x ∈ lowerBounds S) ∧
    (IsGreatest S x ↔ x ∈ S ∧ x ∈ upperBounds S) := ⟨Iff.rfl, Iff.rfl⟩
abbrev MinimumAndMaximum := @definition_b_6_3

theorem p271_l28 : (IsLeast S x → IsLeast S y → x = y) ∧
    (IsGreatest S x → IsGreatest S y → x = y) :=
  ⟨IsLeast.unique, IsGreatest.unique⟩
abbrev ExtremaAreUnique := @p271_l28

theorem theorem_b_6_4 (finite : S.Finite) (inhabited : S.Nonempty) :
    (∃ x, IsGreatest S x) ∧ ∃ y, IsLeast S y := by
  obtain ⟨x, member, upper⟩ := Set.exists_max_image S id finite inhabited
  obtain ⟨y, belongs, lower⟩ := Set.exists_min_image S id finite inhabited
  exact ⟨⟨x, member, fun a => upper a⟩, y, belongs, fun a => lower a⟩
abbrev FiniteNonemptySetHasBothExtrema := @theorem_b_6_4

theorem p272_l03 : ¬(∃ x, IsLeast (univ : Set ℤ) x) ∧
    ¬(∃ x, IsGreatest (univ : Set ℤ) x) := by
  constructor
  · rintro ⟨x, _, least⟩
    exact (sub_lt_self x zero_lt_one).not_ge (least (mem_univ (x - 1)))
  · rintro ⟨x, _, greatest⟩
    exact (lt_add_one x).not_ge (greatest (mem_univ (x + 1)))
abbrev IntegersLackBothExtrema := p272_l03

theorem p272_l05 : (IsGreatest S x → IsLUB S x) ∧ (IsLeast S x → IsGLB S x) :=
  ⟨IsGreatest.isLUB, IsLeast.isGLB⟩
abbrev AttainedBoundsAreSharp := @p272_l05

theorem definition_b_6_5 (_inhabited : S.Nonempty) :
    (IsLUB S x ↔ IsLeast (upperBounds S) x) ∧
    (IsGLB S x ↔ IsGreatest (lowerBounds S) x) := ⟨Iff.rfl, Iff.rfl⟩
abbrev LeastUpperAndGreatestLowerBound := @definition_b_6_5

theorem theorem_b_6_6_i (sharp : IsLUB S x) : x ≤ y ↔ ∀ a ∈ S, a ≤ y :=
  ⟨fun comparison _ member => (sharp.1 member).trans comparison,
    fun bound => sharp.2 (fun a => bound a)⟩
abbrev SupremumComparisonTest := @theorem_b_6_6_i

theorem theorem_b_6_6_ii (sharp : IsGLB S x) : y ≤ x ↔ ∀ a ∈ S, y ≤ a :=
  ⟨fun comparison _ member => comparison.trans (sharp.1 member),
    fun bound => sharp.2 (fun a => bound a)⟩
abbrev InfimumComparisonTest := @theorem_b_6_6_ii
end

def definition_b_6_7_well (X : Type*) [LinearOrder X] : Prop :=
  ∀ S : Set X, S.Nonempty → ∃ x, IsLeast S x
abbrev WellOrderedByMinima := definition_b_6_7_well

def definition_b_6_7_enumerative (X : Type*) [LinearOrder X] : Prop :=
  ∀ S : Set X, S.Nonempty →
    (BddAbove S → ∃ x, IsGreatest S x) ∧ (BddBelow S → ∃ x, IsLeast S x)
abbrev EnumerativelyOrdered := definition_b_6_7_enumerative

def definition_b_6_7_complete (X : Type*) [LinearOrder X] : Prop :=
  ∀ S : Set X, S.Nonempty → BddAbove S → ∃ x, IsLUB S x
abbrev OrderCompleteForNonemptyBoundedSets := definition_b_6_7_complete

theorem p272_l22 : WellOrderedByMinima ℕ+ ∧ EnumerativelyOrdered ℕ+ := by
  classical
  have least : WellOrderedByMinima ℕ+ := by
    intro S inhabited
    have witness : ∃ n, n ∈ S := inhabited
    exact ⟨PNat.find witness, PNat.find_spec witness, fun _ => PNat.find_min' witness⟩
  refine ⟨least, fun S inhabited => ⟨?_, fun _ => least S inhabited⟩⟩
  rintro ⟨bound, upper⟩
  have finite : S.Finite := (Set.finite_Icc (1 : ℕ+) bound).subset
    (fun n member => ⟨show 1 ≤ n.val from n.pos, upper member⟩)
  exact (theorem_b_6_4 finite inhabited).1
abbrev CountingOrderHasMinimaAndBoundedMaxima := p272_l22

theorem theorem_b_6_8 : OrderCompleteForNonemptyBoundedSets ℝ :=
  fun S inhabited bounded => ⟨sSup S, isLUB_csSup inhabited bounded⟩
abbrev RealOrderCompleteness := theorem_b_6_8

end OSearcoid.MetricSpaces.AppendixB
