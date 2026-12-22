import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Set
import Mathlib.Order.Monotone.Basic

noncomputable section

namespace Lang.UndergraduateAlgebra.Appendix

theorem p390_l12 (A : Type*) : (Infinite A ↔ ¬Finite A) ∧ (Infinite A → Nonempty A) :=
  ⟨not_finite_iff_infinite.symm, fun h => @Infinite.nonempty A h⟩
abbrev InfiniteExactlyNotFinite := @p390_l12

theorem p390_l15 {A : Type*} [DecidableEq A] (pick : Finset A → A) (fresh : ∀ s, pick s ∉ s) :
    ∃! S : ℕ → Finset A, S 0 = ∅ ∧ (∀ n, S (n + 1) = insert (pick (S n)) (S n)) ∧
      Function.Injective (fun n => pick (S n)) := by
  let S : ℕ → Finset A := Nat.rec (motive := fun _ => Finset A) ∅ (fun _ s => insert (pick s) s)
  have hs (n : ℕ) : S (n + 1) = insert (pick (S n)) (S n) := rfl
  have hmono : Monotone S := monotone_nat_of_le_succ fun n => by
    rw [hs]
    exact Finset.subset_insert _ _
  refine ⟨S, ⟨rfl, hs, ?_⟩, ?_⟩
  · apply Function.Injective.of_lt_imp_ne
    intro i j hij heq
    have hmem : pick (S i) ∈ S (i + 1) := by rw [hs]; exact Finset.mem_insert_self _ _
    have hsub : S (i + 1) ⊆ S j := hmono hij
    exact fresh (S j) (heq ▸ hsub hmem)
  · intro T hT
    funext n
    induction n with
    | zero => exact hT.1
    | succ n ih => rw [hT.2.1 n, hs n, ih]
abbrev SuccessiveFreshChoices := @p390_l15

theorem p390_l14 (A : Type*) [Infinite A] : ∃ s : Set A, Nonempty (ℕ ≃ s) := by
  classical
  let pick (s : Finset A) := Classical.choose (Infinite.exists_notMem_finset s)
  have fresh (s : Finset A) : pick s ∉ s := Classical.choose_spec (Infinite.exists_notMem_finset s)
  obtain ⟨S, hS, _⟩ := p390_l15 pick fresh
  let f (n : ℕ) := pick (S n)
  exact ⟨Set.range f, ⟨Equiv.ofInjective f hS.2.2⟩⟩
abbrev DenumerableSubset := @p390_l14

end Lang.UndergraduateAlgebra.Appendix
