import Kaplansky.SetTheoryAndMetricSpaces.Section2_2.Cardinals
import Mathlib.Order.Extension.Linear
import Mathlib.Algebra.Group.Equiv.Defs

namespace Kaplansky.SetTheoryAndMetricSpaces.Section2_3
open Set Function Cardinal
universe u v

abbrev cardinalLE : Cardinal.{u} → Cardinal.{u} → Prop := (· ≤ ·)
abbrev CardinalLessOrEqual := @cardinalLE
abbrev cardinalLT : Cardinal.{u} → Cardinal.{u} → Prop := (· < ·)
abbrev CardinalStrictComparison := @cardinalLT
abbrev powerSetCardinal (c : Cardinal.{u}) : Cardinal.{u} := 2 ^ c
abbrev PowerSetCardinal := powerSetCardinal
abbrev bilateralCycle {α : Type u} (f : α → α) (a : ℤ ↪ α) : Prop :=
  ∀ i, f (a i) = a (i + 1)
abbrev BilateralInfiniteCycle := @bilateralCycle
abbrev unilateralCycle {α : Type u} (f : α → α) (a : ℕ ↪ α) : Prop :=
  (∀ i, f (a i) = a (i + 1)) ∧ a 0 ∉ range f
abbrev UnilateralInfiniteCycle := @unilateralCycle
abbrev integerIterate {α : Type u} (f : Equiv.Perm α) (n : ℤ) : Equiv.Perm α := f ^ n
abbrev IntegerIterate := @integerIterate
abbrev maximalElement {α : Type u} [Preorder α] (x : α) : Prop := IsMax x
abbrev MaximalElement := @maximalElement

theorem theorem_7 {α : Type u} {β : Type v} {f : α → β} {g : β → α}
    (hf : Injective f) (hg : Injective g) : ∃ h : α → β, Bijective h :=
  Embedding.schroeder_bernstein hf hg
abbrev CantorSchroederBernstein := @theorem_7

theorem theorem_8 {α : Type u} (f : α → α) (hf : Injective f)
    (C : Set α) (hC : range f ⊆ C) : Nonempty (α ≃ C) :=
  Embedding.antisymm ⟨fun x => ⟨f x, hC (mem_range_self x)⟩,
    fun _ _ h => hf (congrArg Subtype.val h)⟩ ⟨Subtype.val, Subtype.val_injective⟩
abbrev IntermediateSubsetIsEquinumerous := @theorem_8

theorem theorem_9 : IsPartialOrder Cardinal.{u} (· ≤ ·) := inferInstance
abbrev CardinalComparisonIsPartialOrder := theorem_9

theorem theorem_10 (α : Type u) (β : Type v) :
    Nonempty (α ↪ β) ∨ Nonempty (β ↪ α) := Embedding.total α β
abbrev SetsAreComparableByInjection := theorem_10

theorem theorem_11 : IsLinearOrder Cardinal.{u} (· ≤ ·) := inferInstance
abbrev CardinalNumbersAreLinearlyOrdered := theorem_11

theorem zornPrinciple {α : Type u} [PartialOrder α]
    (h : ∀ C : Set α, IsChain (· ≤ ·) C → BddAbove C) : ∃ x : α, IsMax x :=
  zorn_le h
abbrev ZornPrinciple := @zornPrinciple

theorem cardinalLEIffEmbedding (α β : Type u) :
    (#α ≤ #β ↔ Nonempty (α ↪ β)) ∧
    (∀ (A B : Type u), Nonempty (α ≃ A) → Nonempty (β ≃ B) →
      (#α ≤ #β ↔ #A ≤ #B)) := by
  refine ⟨Cardinal.le_def α β, ?_⟩
  rintro A B ⟨e⟩ ⟨f⟩
  rw [e.cardinal_eq, f.cardinal_eq]
abbrev CardinalComparisonByEmbedding := cardinalLEIffEmbedding

theorem finiteBelowInfinite (n : ℕ) (c : Cardinal.{u}) (hc : ℵ₀ ≤ c) :
    (n : Cardinal) < c := (Cardinal.natCast_lt_aleph0 (n := n)).trans_le hc
abbrev FiniteBelowInfinite := finiteBelowInfinite

theorem alephZeroComparison (α : Type u) :
    (Infinite α → ℵ₀ ≤ #α) ∧ (Uncountable α → ℵ₀ < #α) :=
  ⟨fun _ => Cardinal.aleph0_le_mk α, fun _ => Cardinal.aleph0_lt_mk⟩
abbrev AlephZeroComparison := alephZeroComparison

theorem properImageEqualCardinal :
    Injective Nat.succ ∧ ¬Surjective Nat.succ ∧ #(range Nat.succ) = #ℕ := by
  refine ⟨Nat.succ_injective, ?_, (Equiv.ofInjective Nat.succ Nat.succ_injective).cardinal_eq.symm⟩
  intro h
  obtain ⟨n, hn⟩ := h 0
  omega
abbrev ProperImageEqualCardinal := properImageEqualCardinal

theorem cardinalReflexiveTransitive :
    (∀ c : Cardinal.{u}, c ≤ c) ∧
    (∀ a b c : Cardinal.{u}, a ≤ b → b ≤ c → a ≤ c) :=
  ⟨le_refl, fun _ _ _ => le_trans⟩
abbrev CardinalReflexiveTransitive := cardinalReflexiveTransitive

theorem singletonInjection (α : Type u) : Injective (fun x : α => ({x} : Set α)) :=
  singleton_injective
abbrev SingletonInjection := singletonInjection

theorem cantorStrictInequality (c : Cardinal.{u}) : c < 2 ^ c := Cardinal.cantor c
abbrev CantorStrictInequality := cantorStrictInequality

theorem iteratedPowerSetsStrictMono (c : Cardinal.{u}) :
    StrictMono (fun n : ℕ => (fun d : Cardinal.{u} => 2 ^ d)^[n] c) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [Function.iterate_succ_apply']
  exact Cardinal.cantor _
abbrev IteratedPowerSetsStrictMono := iteratedPowerSetsStrictMono

theorem antichainElementsMaximal {α : Type u} [PartialOrder α]
    (h : IsAntichain (· ≤ ·) (univ : Set α)) (x : α) : IsMax x := by
  intro y hxy
  exact (h.eq (mem_univ _) (mem_univ _) hxy).ge
abbrev AntichainElementsMaximal := @antichainElementsMaximal

theorem powerSetCardinalWellDefined {α β : Type u} (e : α ≃ β) :
    #(Set α) = 2 ^ #α ∧ Nonempty (Set α ≃ Set β) := by
  refine ⟨Cardinal.mk_set, Cardinal.eq.mp ?_⟩
  rw [Cardinal.mk_set, Cardinal.mk_set, e.cardinal_eq]
abbrev PowerSetCardinalWellDefined := @powerSetCardinalWellDefined

end Kaplansky.SetTheoryAndMetricSpaces.Section2_3
