import Halmos.NaiveSetTheory.Section02.Specification
import Mathlib.Data.Set.Insert

/-! Empty sets, unordered pairs, and comprehension. -/
namespace Halmos.NaiveSetTheory.Section03

universe u

theorem axiom_P016L004 : ∃ _ : ZFSet.{u}, True := ⟨∅, trivial⟩
abbrev ThereExistsASet := @axiom_P016L004

theorem prose_candidate_P016L008 : ∃ A : ZFSet.{u}, ∀ x, x ∉ A :=
  ⟨∅, ZFSet.notMem_empty⟩
abbrev EmptySetExists := @prose_candidate_P016L008

theorem prose_candidate_P016L012 {α : Type u} {A B : Set α}
    (hA : ∀ x, x ∉ A) (hB : ∀ x, x ∉ B) : A = B :=
  (Set.eq_empty_iff_forall_notMem.mpr hA).trans (Set.eq_empty_iff_forall_notMem.mpr hB).symm
abbrev EmptySetIsUnique := @prose_candidate_P016L012

abbrev prose_candidate_P016L018 {α : Type u} : Set α := ∅
abbrev EmptySet := @prose_candidate_P016L018

theorem theorem_P016L019 {α : Type u} (A : Set α) : ∅ ⊆ A := Set.empty_subset A
abbrev EmptySetIsSubset := @theorem_P016L019

theorem axiom_P017L013 (a b : ZFSet.{u}) : ∃ A : ZFSet.{u}, a ∈ A ∧ b ∈ A :=
  ⟨{a, b}, by simp, by simp⟩
abbrev Pairing := @axiom_P017L013

theorem theorem_P017L022 (a b : ZFSet.{u}) :
    (∃ A : ZFSet.{u}, a ∈ A ∧ b ∈ A) ↔
      ∃ B : ZFSet.{u}, ∀ x, x ∈ B ↔ x = a ∨ x = b := by
  constructor
  · intro _; exact ⟨{a, b}, fun _ => ZFSet.mem_pair⟩
  · rintro ⟨B, h⟩
    exact ⟨B, (h a).mpr (Or.inl rfl), (h b).mpr (Or.inr rfl)⟩
abbrev ExactPairExists := @theorem_P017L022

theorem prose_candidate_P017L029 {α : Type u} (a b : α) {A B : Set α}
    (hA : ∀ x, x ∈ A ↔ x = a ∨ x = b) (hB : ∀ x, x ∈ B ↔ x = a ∨ x = b) :
    A = B := Set.ext fun x => (hA x).trans (hB x).symm
abbrev ExactPairIsUnique := @prose_candidate_P017L029

abbrev prose_candidate_P017L032 {α : Type u} (a b : α) : Set α := {a, b}
abbrev UnorderedPair := @prose_candidate_P017L032

abbrev definition_P018L013 {α : Type u} (a : α) : Set α := {a}
abbrev Singleton := @definition_P018L013

theorem SingletonBridge {α : Type u} (a : α) : UnorderedPair a a = Singleton a :=
  Set.pair_eq_singleton a

theorem prose_candidate_P018L016 {α : Type u} :
    (∅ : Set (Set α)) ≠ {∅} := (Set.singleton_ne_empty (∅ : Set α)).symm
abbrev EmptySetDiffersFromItsSingleton := @prose_candidate_P018L016

theorem theorem_P018L018 {α : Type u} (a : α) (A : Set α) :
    a ∈ A ↔ {a} ⊆ A := Set.singleton_subset_iff.symm
abbrev MembershipIffSingletonSubset := @theorem_P018L018

theorem theorem_P018L020 (a : ZFSet.{u}) : ∃ A : ZFSet.{u}, a ∈ A :=
  ⟨{a}, by simp⟩
abbrev EverySetBelongsToASet := @theorem_P018L020

theorem exercise_P018L028 :
    Function.Injective (fun n : ℕ =>
      Nat.rec (motive := fun _ => ZFSet.{u}) ∅ (fun _ a => {a}) n) ∧
      ({∅, ∅} : ZFSet.{u}) = {∅} := by
  constructor
  · intro n
    induction n with
    | zero =>
      intro m h
      cases m with
      | zero => rfl
      | succ m =>
        change (∅ : ZFSet.{u}) = {Nat.rec (motive := fun _ => ZFSet.{u}) ∅ (fun _ a => {a}) m} at h
        have hm : Nat.rec (∅ : ZFSet.{u}) (fun _ a => {a}) m ∈
            ({Nat.rec (∅ : ZFSet.{u}) (fun _ a => {a}) m} : ZFSet.{u}) := by simp
        rw [← h] at hm
        exact (ZFSet.notMem_empty _ hm).elim
    | succ n ih =>
      intro m h
      cases m with
      | zero =>
        change ({Nat.rec (motive := fun _ => ZFSet.{u}) ∅ (fun _ a => {a}) n} : ZFSet.{u}) = ∅ at h
        have hn : Nat.rec (∅ : ZFSet.{u}) (fun _ a => {a}) n ∈
            ({Nat.rec (∅ : ZFSet.{u}) (fun _ a => {a}) n} : ZFSet.{u}) := by simp
        rw [h] at hn
        exact (ZFSet.notMem_empty _ hn).elim
      | succ m => exact congrArg Nat.succ (ih (ZFSet.singleton_injective h))
  · exact ZFSet.pair_eq_singleton ∅
abbrev PairConstructionsCanRepeat := @exercise_P018L028

abbrev prose_candidate_P018L034 {α : Type u} := @setOf α
abbrev SetBuilder := @prose_candidate_P018L034

theorem theorem_P018L036 {α : Type u} (a b : α) :
    {x | x = a ∨ x = b} = ({a, b} : Set α) := by ext; simp
abbrev PairByComprehension := @theorem_P018L036

theorem theorem_P018L044 {α : Type u} (A : Set α) : {x | x ∈ A} = A := Set.setOf_mem_eq
abbrev MembershipComprehension := @theorem_P018L044

theorem theorem_P019L009 {α : Type u} (A : Set α) (p : α → Prop) :
    {x | x ∈ A ∧ p x} = {x ∈ A | p x} := rfl
abbrev BoundedComprehension := @theorem_P019L009

theorem theorem_P019L011 {α : Type u} : {x : α | x ≠ x} = ∅ := by ext; simp
abbrev FalseComprehension := @theorem_P019L011

theorem theorem_P019L014 {α : Type u} (a : α) : {x | x = a} = ({a} : Set α) :=
  Set.setOf_eq_eq_singleton
abbrev EqualityComprehension := @theorem_P019L014

theorem theorem_P019L015 : ¬ ∃ A : ZFSet.{u}, ∀ x, x ∈ A ↔ x ∉ x := by
  rintro ⟨A, h⟩
  have hn : A ∉ A := fun ha => (h A).mp ha ha
  exact hn ((h A).mpr hn)
abbrev RussellClassIsNotASet := @theorem_P019L015

theorem theorem_P019L015O02 : ¬ ∃ A : ZFSet.{u}, ∀ x, x ∈ A ↔ x = x := by
  rintro ⟨A, h⟩
  obtain ⟨B, hB⟩ := Section02.NoUniversalSet A
  exact hB ((h B).mpr rfl)
abbrev UniversalClassIsNotASet := @theorem_P019L015O02

abbrev definition_P019L022 := Set ZFSet.{u}
abbrev DefinableClass := @definition_P019L022

end Halmos.NaiveSetTheory.Section03
