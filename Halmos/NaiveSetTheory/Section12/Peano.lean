import Halmos.NaiveSetTheory.Section11.Infinity
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Set.Prod

/-! Peano properties and ordinary natural-number recursion. -/
namespace Halmos.NaiveSetTheory.Section12

universe u v
open Section11

theorem theorem_P054L011 : (∅ : ZFSet.{u}) ∈ Omega := ZFSet.omega_zero
abbrev ZeroIsNatural := @theorem_P054L011

theorem theorem_P054L018 (n : ZFSet.{u}) (hn : n ∈ Omega) : Successor n ∈ Omega := ZFSet.omega_succ hn
abbrev SuccessorIsNatural := @theorem_P054L018

theorem theorem_P054L024 (S : Set ℕ) (h0 : 0 ∈ S) (hs : ∀ n ∈ S, n + 1 ∈ S) : S = Set.univ :=
  Set.eq_univ_of_forall fun n => Nat.rec h0 hs n
abbrev NaturalInduction := @theorem_P054L024

theorem theorem_P054L032 (n : ℕ) : n + 1 ≠ 0 := Nat.succ_ne_zero n
abbrev NaturalSuccessorNonzero := @theorem_P054L032

theorem theorem_P054L037 : Function.Injective Nat.succ := Nat.succ_injective
abbrev NaturalSuccessorInjective := @theorem_P054L037

theorem prose_candidate_P055L011 (n : ℕ) (x : ZFSet.{u}) (hx : x ∈ FiniteNumeralNotation n) :
    ¬ FiniteNumeralNotation n ⊆ x := ZFSet.not_subset_of_mem hx
abbrev NaturalNotSubsetOfMember := @prose_candidate_P055L011

theorem theorem_P055L012 (n : ℕ) : (FiniteNumeralNotation n : ZFSet.{u}).IsTransitive :=
  (ZFSet.isOrdinal_toZFSet _).isTransitive
abbrev NaturalIsTransitive := @theorem_P055L012

abbrev prose_candidate_P055L014 := @ZFSet.IsTransitive.{u}
abbrev TransitiveSet := @prose_candidate_P055L014

theorem TransitiveSetBridge (E : ZFSet.{u}) : TransitiveSet E ↔ ∀ x y, x ∈ y → y ∈ E → x ∈ E :=
  ZFSet.isTransitive_iff_mem_trans

theorem theorem_P055L023 (n : ℕ) : (FiniteNumeralNotation n : ZFSet.{u}) ∉ FiniteNumeralNotation n :=
  ZFSet.mem_irrefl _
abbrev NaturalNotSelfMember := @theorem_P055L023

theorem prose_candidate_P056L021 {α : Type v} (a : α) (f : α → α) (s t : ℕ → α)
    (hs0 : s 0 = a) (ht0 : t 0 = a) (hs : ∀ n, s (n + 1) = f (s n))
    (ht : ∀ n, t (n + 1) = f (t n)) : s = t := by
  funext n
  induction n with
  | zero => exact hs0.trans ht0.symm
  | succ n ih => rw [hs, ht, ih]
abbrev NaturalRecursionUnique := @prose_candidate_P056L021

theorem theorem_P056L024 {α : Type v} (a : α) (f : α → α) :
    ∃ s : ℕ → α, s 0 = a ∧ ∀ n, s (n + 1) = f (s n) :=
  ⟨fun n => f^[n] a, rfl, fun n => Function.iterate_succ_apply' f n a⟩
abbrev Recursion := @theorem_P056L024

def definition_P056L028 {α : Type v} (a : α) (f : α → α) : Set (Set (ℕ × α)) :=
  {R | (0, a) ∈ R ∧ ∀ n x, (n, x) ∈ R → (n + 1, f x) ∈ R}
abbrev RecursionClosedRelations := @definition_P056L028

theorem theorem_P056L030 {α : Type v} (a : α) (f : α → α) :
    Set.univ ∈ RecursionClosedRelations a f ∧
    ⋂₀ (RecursionClosedRelations a f) ∈ RecursionClosedRelations a f ∧
    ∀ R ∈ RecursionClosedRelations a f, ⋂₀ (RecursionClosedRelations a f) ⊆ R := by
  refine ⟨⟨trivial, fun _ _ _ => trivial⟩, ⟨?_, ?_⟩, ?_⟩
  · exact Set.mem_sInter.mpr fun R hR => hR.1
  · intro n x hx
    exact Set.mem_sInter.mpr fun R hR => hR.2 n x (Set.mem_sInter.mp hx R hR)
  · intro R hR; exact Set.sInter_subset_of_mem hR
abbrev RecursionLeastClosedRelation := @theorem_P056L030

theorem prose_candidate_P056L032 {α : Type v} (a : α) (f : α → α) :
    ∀ n, ∃ x, (n, x) ∈ ⋂₀ (RecursionClosedRelations a f) := by
  intro n
  induction n with
  | zero => exact ⟨a, (RecursionLeastClosedRelation a f).2.1.1⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := ih
    exact ⟨f x, (RecursionLeastClosedRelation a f).2.1.2 n x hx⟩
abbrev RecursionRelationTotal := @prose_candidate_P056L032

theorem prose_candidate_P056L033 {α : Type v} (a : α) (f : α → α) :
    ∀ n x y, (n, x) ∈ ⋂₀ (RecursionClosedRelations a f) →
      (n, y) ∈ ⋂₀ (RecursionClosedRelations a f) → x = y := by
  let G := Set.univ.graphOn (fun n => f^[n] a)
  have hG : G ∈ RecursionClosedRelations a f := by
    refine ⟨by simp [G], ?_⟩
    intro n x hx
    have he : f^[n] a = x := (Set.mem_graphOn.mp hx).2
    exact Set.mem_graphOn.mpr ⟨trivial, by rw [Function.iterate_succ_apply', he]⟩
  intro n x y hx hy
  have hsub := (RecursionLeastClosedRelation a f).2.2 G hG
  exact (Set.mem_graphOn.mp (hsub hx)).2.symm.trans (Set.mem_graphOn.mp (hsub hy)).2
abbrev RecursionRelationSingleValued := @prose_candidate_P056L033

abbrev prose_candidate_P057L021 {α : Type v} (a : α) (f : α → α) (n : ℕ) := f^[n] a
abbrev DefinitionByInduction := @prose_candidate_P057L021

theorem prose_candidate_P057L024 (n : ℕ) (hn : n ≠ 0) : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero hn
abbrev NonzeroNaturalIsSuccessor := @prose_candidate_P057L024

theorem exercise_P057L024O02 : (Omega : ZFSet.{u}).IsTransitive := by
  have hsub (n : ℕ) : (FiniteNumeralNotation n : ZFSet.{u}) ⊆ Omega := by
    induction n with
    | zero => simp [FiniteNumeralNotation, prose_candidate_P052L021, ZFSet.empty_subset]
    | succ n ih =>
      rw [NumeralSuccessorBridge]
      intro x hx
      rcases ZFSet.mem_insert_iff.mp hx with rfl | hx
      · exact (OmegaMembershipBridge _).mpr ⟨n, rfl⟩
      · exact ih hx
  intro x hx
  obtain ⟨n, rfl⟩ := (OmegaMembershipBridge x).mp hx
  exact hsub n
abbrev OmegaIsTransitive := @exercise_P057L024O02

theorem prose_candidate_P057L025 (E : Set ℕ) (hne : E.Nonempty) :
    ∃ k ∈ E, ∀ m ∈ E, m ≠ k → k < m := by
  classical
  refine ⟨Nat.find hne, Nat.find_spec hne, ?_⟩
  intro m hm hmk
  exact lt_of_le_of_ne (Nat.find_min' hne hm) hmk.symm
abbrev SubsetOfNaturalHasLeastMember := @prose_candidate_P057L025

theorem exercise_P057L028 (n : ℕ) : n ≠ n + 1 := Nat.ne_of_lt (Nat.lt_succ_self n)
abbrev NaturalDiffersFromSuccessor := @exercise_P057L028

end Halmos.NaiveSetTheory.Section12
