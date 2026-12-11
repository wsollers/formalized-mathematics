import Kaplansky.SetTheoryAndMetricSpaces.Section2_1.AlgebraicExamples
import Mathlib.Order.CountableDenseLinearOrder

noncomputable section
set_option autoImplicit false
namespace Kaplansky.SetTheoryAndMetricSpaces.Section2_1
universe u v w
variable {α : Type u} {β : Type v} {ι : Type w}

theorem exercise_1 [Countable α] (f : α → β) (hf : Function.Surjective f) :
    Countable β := Function.Surjective.countable hf
abbrev SurjectiveImageIsCountable := @exercise_1

theorem exercise_2 [Countable α] [Countable β] [Finite ι]
    (A : ι → Type u) [∀ i, Countable (A i)] :
    Countable (α × β) ∧ Countable (∀ i, A i) := ⟨inferInstance, inferInstance⟩
abbrev FiniteProductsAreCountable := @exercise_2

theorem exercise_3 [Countable α] : Set.Countable {S : Set α | S.Finite} :=
  Set.Countable.setOf_finite
abbrev FiniteSubsetsAreCountable := @exercise_3

theorem exercise_4 : ∃ A : ℕ+ → Set ℕ+,
    (⋃ i, A i) = Set.univ ∧ Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      ∀ i, (A i).Infinite := by
  let e : ℕ+ ≃ ℕ+ × ℕ+ := Classical.choice inferInstance
  let A : ℕ+ → Set ℕ+ := fun i => {x | (e x).1 = i}
  refine ⟨A, ?_, ?_, ?_⟩
  · apply Set.eq_univ_of_forall
    intro x
    exact Set.mem_iUnion.mpr ⟨(e x).1, rfl⟩
  · intro i j hij
    exact Set.disjoint_left.mpr (fun x hi hj => hij (hi.symm.trans hj))
  · intro i
    apply Set.infinite_of_injective_forall_mem (f := fun j : ℕ+ => e.symm (i,j))
    · intro j k h
      exact Prod.mk.inj (e.symm.injective h) |>.2
    · intro j
      simp [A]
abbrev PositiveIntegersPartitionIntoInfiniteSets := exercise_4

theorem exercise_5 [Lattice α] [Countable α] [Uncountable β] :
    (∃ C : Set α, IsChain (· ≤ ·) C ∧ IsCofinal C) ∧
    ¬ ∃ C : Set (Finset β), IsChain (· ≤ ·) C ∧ IsCofinal C := by
  classical
  constructor
  · cases isEmpty_or_nonempty α
    · exact ⟨∅, by simp [IsChain], IsCofinal.of_isEmpty⟩
    · obtain ⟨e, he⟩ := exists_surjective_nat α
      let u : ℕ → α := Nat.rec (e 0) (fun n a => a ⊔ e (n + 1))
      have hm : Monotone u := monotone_nat_of_le_succ (fun n => le_sup_left)
      have hu (n : ℕ) : e n ≤ u n := by
        cases n with
        | zero => exact le_rfl
        | succ n => exact le_sup_right
      refine ⟨Set.range u, hm.isChain_range, ?_⟩
      intro x
      obtain ⟨n, rfl⟩ := he x
      exact ⟨u n, ⟨n, rfl⟩, hu n⟩
  · rintro ⟨C, hchain, hcofinal⟩
    have hi : Function.Injective (fun S : C => S.val.card) := by
      intro S T heq
      apply Subtype.ext
      by_cases hst : S.val = T.val
      · exact hst
      · rcases hchain S.property T.property hst with h | h
        · exact Finset.eq_of_subset_of_card_le h heq.ge
        · exact (Finset.eq_of_subset_of_card_le h heq.le).symm
    letI : Countable C := Function.Injective.countable hi
    have hc : (⋃ S : C, (S.val : Set β)).Countable :=
      Set.countable_iUnion (fun S => S.val.finite_toSet.countable)
    have hall : (⋃ S : C, (S.val : Set β)) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      obtain ⟨S, hS, hx⟩ := hcofinal {x}
      exact Set.mem_iUnion.mpr ⟨⟨S,hS⟩, hx (Finset.mem_singleton_self x)⟩
    exact Set.not_countable_univ (hall ▸ hc)
abbrev CofinalChainsAndUncountableFiniteSubsets := @exercise_5

theorem exercise_6 [LinearOrder α] [Countable α] [DenselyOrdered α]
    [NoMinOrder α] [NoMaxOrder α] [Nonempty α]
    [LinearOrder β] [Countable β] [DenselyOrdered β]
    [NoMinOrder β] [NoMaxOrder β] [Nonempty β] : Nonempty (α ≃o β) :=
  Order.iso_of_countable_dense α β
abbrev CountableDenseOrdersWithoutEndpoints := @exercise_6

end Kaplansky.SetTheoryAndMetricSpaces.Section2_1

