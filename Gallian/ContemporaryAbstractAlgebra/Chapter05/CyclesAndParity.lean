import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.Perm.Cycle.Type

noncomputable section
namespace Gallian.ContemporaryAbstractAlgebra.Chapter05
open Equiv Equiv.Perm
variable {A : Type*} [Fintype A] [DecidableEq A]

abbrev p110_l17 (X : Type*) := Equiv.Perm X
abbrev Permutation := @p110_l17

abbrev p110_l19 (X : Type*) := Subgroup (Equiv.Perm X)
abbrev PermutationGroup := @p110_l19

abbrev p112_l11 (n : ℕ) := Equiv.Perm (Fin n)
abbrev SymmetricGroup := @p112_l11

theorem p112_l14 (n : ℕ) : Fintype.card (Perm (Fin n)) = Nat.factorial n := by
  rw [Fintype.card_perm, Fintype.card_fin]
abbrev SymmetricGroupOrder := @p112_l14

theorem theorem_5_1 (σ : Perm A) : ∃ l : List (Perm A), l.prod = σ ∧
    (∀ c ∈ l, IsCycle c) ∧ l.Pairwise Equiv.Perm.Disjoint :=
  ⟨σ.truncCycleFactors.out.val, σ.truncCycleFactors.out.property⟩
abbrev DisjointCycleDecomposition := @theorem_5_1

theorem theorem_5_2 (σ τ : Perm A) (h : Equiv.Perm.Disjoint σ τ) :
    σ * τ = τ * σ := h.commute
abbrev DisjointCyclesCommute := @theorem_5_2

theorem theorem_5_3 (σ : Perm A) : orderOf σ = σ.cycleType.lcm := σ.lcm_cycleType.symm
abbrev OrderFromCycleLengths := @theorem_5_3

theorem theorem_5_4 (σ : Perm A) : ∃ l : List (Perm A), l.prod = σ ∧ ∀ c ∈ l, IsSwap c :=
  ⟨σ.truncSwapFactors.out.val, σ.truncSwapFactors.out.property⟩
abbrev TranspositionDecomposition := @theorem_5_4

theorem theorem_5_5 (l m : List (Perm A)) (hl : ∀ g ∈ l, IsSwap g)
    (hm : ∀ g ∈ m, IsSwap g) (h : l.prod = m.prod) : (-1 : ℤˣ) ^ l.length = (-1) ^ m.length := by
  exact (sign_prod_list_swap hl).symm.trans ((congrArg sign h).trans (sign_prod_list_swap hm))
abbrev ParityIndependentOfSwapList := @theorem_5_5

def p120_l19 (σ : Perm A) : Prop := sign σ = 1
abbrev EvenPermutation := @p120_l19

theorem theorem_5_6 : ∃ H : Subgroup (Perm A), ∀ σ : Perm A, σ ∈ H ↔ sign σ = 1 :=
  ⟨alternatingGroup A, fun _ => mem_alternatingGroup⟩
abbrev EvenPermutationSubgroup := @theorem_5_6

abbrev p121_l03 (n : ℕ) := alternatingGroup (Fin n)
abbrev AlternatingGroup := @p121_l03

theorem theorem_5_7 [Nontrivial A] : Fintype.card (alternatingGroup A) =
    (Fintype.card A).factorial / 2 := card_alternatingGroup
abbrev AlternatingGroupOrder := @theorem_5_7

theorem exercise_5_10 (f : A → A) :
    (Function.Injective f ↔ Function.Surjective f) ∧
      (Function.Injective Nat.succ ∧ ¬ Function.Surjective Nat.succ) :=
  ⟨Finite.injective_iff_surjective, Nat.succ_injective, fun h => by
    obtain ⟨n, hn⟩ := h 0
    exact Nat.succ_ne_zero n hn⟩
abbrev FiniteEndomapCriterion := @exercise_5_10

theorem exercise_5_13 : ∃ H : Subgroup (Perm A), ∀ σ : Perm A, σ ∈ H ↔ sign σ = 1 :=
  theorem_5_6
abbrev EvenPermutationsClosed := @exercise_5_13

theorem exercise_5_22 (σ τ : Perm A) : sign (σ⁻¹ * τ⁻¹ * σ * τ) = 1 := by
  simp only [map_mul, map_inv]
  rw [mul_right_comm (sign σ)⁻¹, inv_mul_cancel, one_mul, inv_mul_cancel]
abbrev CommutatorIsEven := @exercise_5_22

theorem exercise_5_42 (σ τ : Perm A) : sign (σ * τ * σ⁻¹) = sign τ := by
  rw [map_mul, map_mul, map_inv, mul_comm (sign σ), mul_assoc, mul_inv_cancel, mul_one]
abbrev ConjugationPreservesSign := @exercise_5_42

end Gallian.ContemporaryAbstractAlgebra.Chapter05
