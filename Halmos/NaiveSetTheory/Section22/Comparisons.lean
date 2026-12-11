import Halmos.NaiveSetTheory.Section21.Powers
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.IntervalCases

namespace Halmos.NaiveSetTheory.Section22
universe u
open scoped Cardinal

theorem ZFSetFiniteCardBridge (A : ZFSet.{u}) :
    (A : Set ZFSet.{u}).Finite ↔ A.card < ℵ₀ := by
  change Finite A ↔ _
  rw [← Cardinal.mk_lt_aleph0_iff,ZFSet.cardinalMk_coe_sort,Cardinal.lift_lt_aleph0]

theorem exercise_P094L019 (A : ZFSet.{u}) :
    (A ∈ A → Section11.Successor A = A) ∧
    (A ∉ A → (A : Set ZFSet.{u}).Finite →
      (Section11.Successor A).card = A.card + 1 ∧ A.card < (Section11.Successor A).card) ∧
    (¬ (A : Set ZFSet.{u}).Finite → (Section11.Successor A).card = A.card) := by
  refine ⟨?_,?_,?_⟩
  · intro ha
    ext x
    simp only [Section11.Successor,Section11.prose_candidate_P051L042,ZFSet.mem_insert_iff]
    exact ⟨fun h => h.elim (fun h => h ▸ ha) id,Or.inr⟩
  · intro ha hf
    have he := ZFSet.card_insert ha
    refine ⟨he,?_⟩
    rw [he]
    obtain ⟨n,hn⟩ := Cardinal.lt_aleph0.mp ((ZFSetFiniteCardBridge A).mp hf)
    rw [hn,← Nat.cast_add_one]
    exact_mod_cast Nat.lt_succ_self n
  · intro hi
    have hbig : ℵ₀ ≤ A.card := le_of_not_gt (fun h => hi ((ZFSetFiniteCardBridge A).mpr h))
    by_cases ha : A ∈ A
    · have he : Section11.Successor A = A := by
        ext x
        simp only [Section11.Successor,Section11.prose_candidate_P051L042,ZFSet.mem_insert_iff]
        exact ⟨fun h => h.elim (fun h => h ▸ ha) id,Or.inr⟩
      rw [he]
    · exact (ZFSet.card_insert ha).trans (Cardinal.add_one_eq hbig)
abbrev CompareSetWithSuccessor := @exercise_P094L019

theorem exercise_P094L019O02 (A : Type u) : Nonempty (Set A ≃ (A → Bool)) :=
  ⟨Equiv.ofBijective Section08.CharacteristicFunction Section08.CharacteristicFunctionsCorrespondToSubsets⟩
abbrev ComparePowerSetWithBinaryFunctions := @exercise_P094L019O02

theorem FactorialPowerComparison (n : ℕ) :
    (n.factorial = 2^n ↔ n=0) ∧
    (n.factorial < 2^n ↔ n=1 ∨ n=2 ∨ n=3) ∧
    (2^n < n.factorial ↔ 4 ≤ n) := by
  have hlarge : ∀ n : ℕ, 4 ≤ n → 2^n < n.factorial := by
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => norm_num [Nat.factorial]
    | succ n hn ih =>
      rw [Nat.factorial_succ,pow_succ]
      have hp := Nat.factorial_pos n
      have hq : 0 < 2^n := Nat.pow_pos (by decide)
      nlinarith
  by_cases h : 4 ≤ n
  · have hh := hlarge n h
    omega
  · interval_cases n <;> norm_num [Nat.factorial]

theorem FiniteSelfInjectionCard (A : Type u) [Fintype A] :
    #(A ↪ A) = (Fintype.card A).factorial ∧ #(Finset A) = 2 ^ (Fintype.card A) := by
  classical
  constructor
  · rw [Cardinal.mk_fintype,Fintype.card_embedding_eq,Nat.descFactorial_self]
  · exact Cardinal.mk_finset_of_fintype

theorem InfiniteSelfInjectionCard (A : Type u) [Infinite A] :
    #(A ↪ A) = 2 ^ #A ∧ #(Finset A) = #A ∧ #(Finset A) < #(A ↪ A) := by
  have he : #(A ↪ A) = 2 ^ #A := by
    rw [Cardinal.mk_embedding_eq_arrow_of_le le_rfl,Cardinal.mk_arrow,Cardinal.lift_id,
      Cardinal.power_self_eq (Cardinal.aleph0_le_mk A)]
  have hf := Cardinal.mk_finset_of_infinite A
  exact ⟨he,hf,by rw [he,hf]; exact Cardinal.cantor _⟩

theorem exercise_P094L019O03 (A : Type u) :
    (∀ h : Fintype A, letI := h;
      #(A ↪ A) = (Fintype.card A).factorial ∧ #(Finset A) = 2 ^ (Fintype.card A)) ∧
    (∀ n : ℕ, (n.factorial = 2^n ↔ n=0) ∧
      (n.factorial < 2^n ↔ n=1 ∨ n=2 ∨ n=3) ∧ (2^n < n.factorial ↔ 4 ≤ n)) ∧
    (Infinite A → #(A ↪ A) = 2 ^ #A ∧ #(Finset A) = #A ∧ #(Finset A) < #(A ↪ A)) :=
  ⟨fun _ => FiniteSelfInjectionCard A,FactorialPowerComparison,fun _ => InfiniteSelfInjectionCard A⟩
abbrev CompareSelfInjectionsWithFiniteSubsets := @exercise_P094L019O03

end Halmos.NaiveSetTheory.Section22

