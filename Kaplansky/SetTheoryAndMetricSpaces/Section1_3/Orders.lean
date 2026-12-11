import Kaplansky.SetTheoryAndMetricSpaces.Section1_2.Operations
import Mathlib.Data.Real.Basic
import Mathlib.Data.EReal.Basic
import Mathlib.Order.Antichain
import Mathlib.Order.UpperLower.Basic
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Order.Cover
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Lattice.Fold

/-! # Section 1.3: Order and lattice vocabulary
All source definitions are aliases to Mathlib notions. The historical planned
name `PartialOrderData` is only an alias to `PartialOrder`, not a new structure.
-/
noncomputable section
set_option autoImplicit false
namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_3
universe u
variable {α : Type u}

abbrev PartialOrderData := @PartialOrder
abbrev PartiallyOrderedSet := @PartialOrderData

abbrev chain := @LinearOrder
abbrev Chain := @chain

abbrev upperBound := @upperBounds
abbrev UpperBound := @upperBound

abbrev lowerBound := @lowerBounds
abbrev LowerBound := @lowerBound

abbrev leastUpperBound := @IsLUB
abbrev LeastUpperBound := @leastUpperBound

abbrev greatestLowerBound := @IsGLB
abbrev GreatestLowerBound := @greatestLowerBound

abbrev topElement := @IsTop
abbrev TopElement := @topElement

abbrev bottomElement := @IsBot
abbrev BottomElement := @bottomElement

abbrev lattice := @Lattice
abbrev Lattice := @lattice

abbrev completeLattice := @CompleteLattice
abbrev CompleteLattice := @completeLattice

abbrev distributiveLattice := @DistribLattice
abbrev DistributiveLattice := @distributiveLattice

abbrev complementedLattice := @ComplementedLattice
abbrev ComplementedLattice := @complementedLattice

abbrev booleanAlgebra := @BooleanAlgebra
abbrev BooleanAlgebra := @booleanAlgebra

abbrev complementOfElement := @IsCompl
abbrev ComplementOfElement := @complementOfElement

abbrev conditionallyCompleteLattice := @ConditionallyCompleteLattice
abbrev ConditionallyCompleteLattice := @conditionallyCompleteLattice

abbrev upperSegment := @IsUpperSet
abbrev UpperSegment := @upperSegment

abbrev lowerSegment := @IsLowerSet
abbrev LowerSegment := @lowerSegment

abbrev convexSubset := @Set.OrdConnected
abbrev ConvexSubset := @convexSubset

abbrev extendedRealNumbers := @EReal
abbrev ExtendedRealNumbers := @extendedRealNumbers

abbrev inducedPartialOrder [PartialOrder α] (S : Set α) : PartialOrder S := inferInstance
abbrev InducedPartialOrder := @inducedPartialOrder

abbrev strictComparison [Preorder α] (a b : α) := a < b
abbrev StrictComparison := @strictComparison

abbrev reversedComparison [Preorder α] (a b : α) := b ≤ a
abbrev ReversedComparison := @reversedComparison

abbrev totallyUnordered [PartialOrder α] := IsAntichain (· ≤ ·) (Set.univ : Set α)
abbrev TotallyUnordered := @totallyUnordered

abbrev directlyAbove [Preorder α] (a b : α) := a ⋖ b
abbrev DirectlyAbove := @directlyAbove

abbrev join [SemilatticeSup α] (a b : α) := a ⊔ b
abbrev Join := @join

abbrev meet [SemilatticeInf α] (a b : α) := a ⊓ b
abbrev Meet := @meet

abbrev subchain [Preorder α] (S : Set α) := IsChain (· ≤ ·) S
abbrev Subchain := @subchain

abbrev antichainSubset [Preorder α] (S : Set α) := IsAntichain (· ≤ ·) S
abbrev AntichainSubset := @antichainSubset

theorem orderReflexivity [PartialOrder α] (a : α) : a ≤ a := le_refl a
abbrev OrderReflexivity := @orderReflexivity

theorem orderAntisymmetry [PartialOrder α] {a b : α} (hab : a ≤ b) (hba : b ≤ a) : a = b := le_antisymm hab hba
abbrev OrderAntisymmetry := @orderAntisymmetry

theorem orderTransitivity [PartialOrder α] {a b c : α} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := le_trans hab hbc
abbrev OrderTransitivity := @orderTransitivity

theorem equalityPartialOrder (α : Type u) : IsPartialOrder α Eq where
  refl := fun _ => rfl
  trans := fun _ _ _ h k => h.trans k
  antisymm := fun _ _ h _ => h
abbrev EqualityPartialOrder := @equalityPartialOrder

theorem realNumbersFormChain : IsChain (· ≤ ·) (Set.univ : Set ℝ) := isChain_of_trichotomous _
abbrev RealNumbersFormChain := @realNumbersFormChain

theorem subsetInheritsChain [PartialOrder α] (S T : Set α) (hS : IsChain (· ≤ ·) S) (hTS : T ⊆ S) : IsChain (· ≤ ·) T := hS.mono hTS
abbrev SubsetInheritsChain := @subsetInheritsChain

theorem realSubsetsAreChains (S : Set ℝ) : IsChain (· ≤ ·) S := isChain_of_trichotomous S
abbrev RealSubsetsAreChains := @realSubsetsAreChains

theorem finiteChainHasSmallestElement [LinearOrder α] (S : Set α) (hS : S.Finite) (hne : S.Nonempty) :
    ∃ a, IsLeast S a := by
  classical
  have h := hS.toFinset_nonempty.mpr hne
  exact ⟨hS.toFinset.min' h, by simpa using hS.toFinset.isLeast_min' h⟩
abbrev FiniteChainHasSmallestElement := @finiteChainHasSmallestElement

theorem finiteChainOrderType [LinearOrder α] [Fintype α] (n : ℕ) (hn : Fintype.card α = n) :
    Nonempty (α ≃o Fin n) := ⟨(Fintype.orderIsoFinOfCardEq α hn).symm⟩
abbrev FiniteChainOrderType := @finiteChainOrderType

theorem powerSetPartialOrder (A : Set α) : IsPartialOrder (Set A) (· ⊆ ·) := inferInstance
abbrev PowerSetPartialOrder := @powerSetPartialOrder

theorem leastUpperBoundUnique [PartialOrder α] (S : Set α) {a b : α} (ha : IsLUB S a) (hb : IsLUB S b) : a = b := ha.unique hb
abbrev LeastUpperBoundUnique := @leastUpperBoundUnique

theorem greatestLowerBoundUnique [PartialOrder α] (S : Set α) {a b : α} (ha : IsGLB S a) (hb : IsGLB S b) : a = b := ha.unique hb
abbrev GreatestLowerBoundUnique := @greatestLowerBoundUnique

theorem wholeSetUpperBoundIffTop [PartialOrder α] (a : α) : a ∈ upperBounds (Set.univ : Set α) ↔ IsTop a := by simp [upperBounds, IsTop]
abbrev WholeSetUpperBoundIffTop := @wholeSetUpperBoundIffTop

theorem realChainHasNoUpperBound : ¬ BddAbove (Set.univ : Set ℝ) := not_bddAbove_univ
abbrev RealChainHasNoUpperBound := @realChainHasNoUpperBound

theorem extendedRealCompleteness (S : Set EReal) : (∃ u, IsLUB S u) ∧ ∃ l, IsGLB S l :=
  ⟨⟨sSup S, isLUB_sSup S⟩, ⟨sInf S, isGLB_sInf S⟩⟩
abbrev ExtendedRealCompleteness := @extendedRealCompleteness

theorem nonemptyFiniteSubsetHasBounds [Lattice α] (S : Set α) (hS : S.Finite) (hne : S.Nonempty) :
    (∃ u, IsLUB S u) ∧ ∃ l, IsGLB S l := by
  classical
  have h := hS.toFinset_nonempty.mpr hne
  exact ⟨⟨hS.toFinset.sup' h id, by simpa using Finset.isLUB_sup' h⟩,
    ⟨hS.toFinset.inf' h id, by simpa using Finset.isGLB_inf' h⟩⟩
abbrev NonemptyFiniteSubsetHasBounds := @nonemptyFiniteSubsetHasBounds

theorem powerSetCompleteComplementedDistributive (A : Set α) :
    (∀ S : Set (Set A), (∃ U, IsLUB S U) ∧ ∃ L, IsGLB S L) ∧
    (∀ B : Set A, IsCompl B Bᶜ) ∧
    (∀ B C D : Set A, B ∩ (C ∪ D) = (B ∩ C) ∪ (B ∩ D) ∧
      B ∪ (C ∩ D) = (B ∪ C) ∩ (B ∪ D)) :=
  ⟨fun S => ⟨⟨sSup S, isLUB_sSup S⟩, ⟨sInf S, isGLB_sInf S⟩⟩,
    fun _ => isCompl_compl, fun B C D =>
      ⟨Set.inter_union_distrib_left B C D, Set.union_inter_distrib_left B C D⟩⟩

abbrev PowerSetCompleteComplementedDistributive := @powerSetCompleteComplementedDistributive

theorem distributiveLawsEquivalent [Lattice α] :
    (∀ a b c : α, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)) ↔
    (∀ a b c : α, a ⊔ (b ⊓ c) = (a ⊔ b) ⊓ (a ⊔ c)) := by
  constructor
  · intro h
    letI : DistribLattice α := DistribLattice.ofInfSupLe (fun a b c => (h a b c).le)
    exact sup_inf_left
  · intro h
    letI : DistribLattice α := { (inferInstance : Lattice α) with
      le_sup_inf := fun a b c => (h a b c).ge }
    exact inf_sup_left
abbrev DistributiveLawsEquivalent := @distributiveLawsEquivalent

end Kaplansky.SetTheoryAndMetricSpaces.Section1_3
