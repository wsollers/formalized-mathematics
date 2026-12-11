import Kaplansky.SetTheoryAndMetricSpaces.Section1_4.FixedPoints
import Mathlib.Data.Setoid.Partition
import Mathlib.Data.Rel
import Mathlib.Order.Antisymmetrization
import Mathlib.Data.Int.Basic

set_option autoImplicit false
namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_5
universe u v
variable {α : Type u} {β : Type v}

abbrev orderedPair := @Prod.mk
abbrev OrderedPair := @orderedPair
abbrev relation := SetRel
abbrev BinaryRelation := relation
abbrev equivalenceRelation := @Equivalence
abbrev EquivalenceRelation := @equivalenceRelation
abbrev reflexivity := @Std.Refl
abbrev Reflexivity := @reflexivity
abbrev symmetry := @Std.Symm
abbrev Symmetry := @symmetry
abbrev transitivity := @IsTrans
abbrev Transitivity := @transitivity
abbrev antisymmetry := @Std.Antisymm
abbrev Antisymmetry := @antisymmetry
abbrev cartesianProduct := @Set.prod
abbrev CartesianProduct := @cartesianProduct
abbrev indexedProduct := @Set.pi
abbrev IndexedCartesianProduct := @indexedProduct
abbrev equivalenceClasses := @Setoid.classes
abbrev EquivalenceClasses := @equivalenceClasses
abbrev invariant (f : α → α) (S : Set α) := Set.MapsTo f S S
abbrev InvariantSubset := @invariant

def indecomposable (f : α → α) (S : Set α) : Prop :=
  invariant f S ∧ ∀ B C : Set α, invariant f B → invariant f C →
    Disjoint B C → B ∪ C = S → B = ∅ ∨ C = ∅
abbrev IndecomposableInvariantSubset := @indecomposable

theorem orderedPairEquality (a c : α) (b d : β) : (a,b) = (c,d) ↔ a = c ∧ b = d :=
  by simp only [Prod.mk.injEq]
abbrev OrderedPairEquality := @orderedPairEquality

theorem exercise_1 :
    Std.Refl (fun A B : Set α => A ⊆ B) ∧
    IsTrans (Set α) (fun A B : Set α => A ⊆ B) ∧
    (Nonempty α → ¬ Std.Symm (fun A B : Set α => A ⊆ B)) ∧
    ¬ Std.Refl (fun a b : ℤ => a > b) ∧
    ¬ Std.Symm (fun a b : ℤ => a > b) ∧
    IsTrans ℤ (fun a b : ℤ => a > b) := by
  refine ⟨⟨fun _ => Set.Subset.rfl⟩, ⟨fun _ _ _ h k => h.trans k⟩, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a⟩ h
    exact h.symm _ _ (Set.empty_subset ({a} : Set α)) (Set.mem_singleton a)
  · intro h
    exact (lt_irrefl (0 : ℤ)) (h.refl 0)
  · intro h
    have := h.symm (a := (1 : ℤ)) (b := 0) (by norm_num)
    norm_num at this
  · exact ⟨fun _ _ _ h k => lt_trans k h⟩
abbrev RelationPropertyExamples := @exercise_1

theorem exercise_2 (P : Set (Set α)) (hcover : ⋃₀ P = Set.univ)
    (hdisjoint : P.PairwiseDisjoint id) :
    Equivalence (fun a b => ∃ S ∈ P, a ∈ S ∧ b ∈ S) := by
  have unique := Setoid.eqv_classes_of_disjoint_union hcover hdisjoint
  refine ⟨?_, ?_, ?_⟩
  · intro a
    obtain ⟨S, ⟨hS, ha⟩, _⟩ := unique a
    exact ⟨S, hS, ha, ha⟩
  · rintro a b ⟨S, hS, ha, hb⟩
    exact ⟨S, hS, hb, ha⟩
  · rintro a b c ⟨S, hS, ha, hb⟩ ⟨T, hT, hb', hc⟩
    have he := Setoid.eq_of_mem_eqv_class unique hS hb hT hb'
    exact ⟨S, hS, ha, he.symm ▸ hc⟩
abbrev PartitionDefinesEquivalence := @exercise_2

theorem exercise_3 (s : Setoid α) :
    Setoid.IsPartition s.classes ∧
    ∀ S ∈ s.classes, ∀ T ∈ s.classes, S = T ∨ Disjoint S T := by
  refine ⟨s.isPartition_classes, ?_⟩
  intro S hS T hT
  by_cases h : S = T
  · exact Or.inl h
  · exact Or.inr (s.isPartition_classes.pairwiseDisjoint hS hT h)
abbrev EquivalenceClassesPartition := @exercise_3

theorem exercise_4 [Preorder α] :
    Equivalence (fun a b : α => a ≤ b ∧ b ≤ a) ∧
    Nonempty (PartialOrder (Antisymmetrization α (· ≤ ·))) ∧
    (∀ a b : α, toAntisymmetrization (· ≤ ·) a ≤ toAntisymmetrization (· ≤ ·) b ↔ a ≤ b) ∧
    (∀ a b : ℤ, (a ∣ b ∧ b ∣ a) ↔ a.natAbs = b.natAbs) := by
  refine ⟨(AntisymmRel.setoid α (· ≤ ·)).iseqv, ⟨inferInstance⟩,
    fun _ _ => toAntisymmetrization_le_toAntisymmetrization_iff, ?_⟩
  intro a b
  rw [← Int.natAbs_dvd_natAbs, ← Int.natAbs_dvd_natAbs]
  exact ⟨fun h => Nat.dvd_antisymm h.1 h.2, fun h => h ▸ ⟨dvd_refl _, dvd_refl _⟩⟩
abbrev PreorderQuotientPartialOrder := @exercise_4
end Kaplansky.SetTheoryAndMetricSpaces.Section1_5

