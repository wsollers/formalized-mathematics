import Halmos.NaiveSetTheory.Section02.Specification
import Halmos.NaiveSetTheory.Section08.Characteristic
import Mathlib.SetTheory.ZFC.Ordinal

/-! Successors and Mathlib's set omega, connected to natural numbers. -/
namespace Halmos.NaiveSetTheory.Section11

universe u v

def definition_P050L005 {α : Type u} (X : Set α) : Set (Set α) :=
  {p ∈ 𝒫 X | ∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ p = {a, b}}
abbrev DistinctPairsInSet := @definition_P050L005

theorem theorem_P050L022 : ¬ ∃ C : ZFSet.{u}, ∀ p, p ∈ C ↔ ∃ a b : ZFSet.{u}, a ≠ b ∧ p = {a, b} := by
  rintro ⟨C, hC⟩
  obtain ⟨x, hx⟩ := Section02.NoUniversalSet (ZFSet.sUnion C)
  have hn : x ≠ ({x} : ZFSet.{u}) := by
    intro h
    have hm : x ∈ ({x} : ZFSet.{u}) := ZFSet.mem_singleton.mpr rfl
    rw [← h] at hm
    exact ZFSet.mem_irrefl x hm
  exact hx (ZFSet.mem_sUnion.mpr ⟨{x, {x}}, (hC _).mpr ⟨x, {x}, hn, rfl⟩, by simp⟩)
abbrev NoSetOfAllDistinctPairs := @theorem_P050L022

abbrev prose_candidate_P051L042 (x : ZFSet.{u}) := insert x x
abbrev Successor := @prose_candidate_P051L042

theorem SuccessorBridge (x : ZFSet.{u}) : Successor x = x ∪ {x} := by
  ext y
  simp [Successor, prose_candidate_P051L042, or_comm]

abbrev notation_P052L010 := @Successor.{u}
abbrev SuccessorPrimeNotation := @notation_P052L010

theorem theorem_P052L018 : (Section08.One : ZFSet.{u}) = Successor Section08.Zero := rfl
abbrev OneIsSuccessorZero := @theorem_P052L018

theorem theorem_P052L019 : (Section08.Two : ZFSet.{u}) = Successor Section08.One := by
  ext x
  simp [Section08.Two, Section08.definition_P040L046, Section08.One, Section08.definition_P040L044,
    Successor, prose_candidate_P051L042, or_comm]
abbrev TwoIsSuccessorOne := @theorem_P052L019

abbrev definition_P052L020 : ZFSet.{u} := Successor Section08.Two
abbrev Three := @definition_P052L020

theorem ThreeBridge : (Three : ZFSet.{u}) = {Section08.Zero, Section08.One, Section08.Two} := by
  ext x
  simp [Three, definition_P052L020, Successor, prose_candidate_P051L042,
    Section08.Two, Section08.definition_P040L046, or_comm, or_assoc]

noncomputable abbrev prose_candidate_P052L021 (n : ℕ) : ZFSet.{u} := Ordinal.toZFSet (n : Ordinal.{u})
noncomputable abbrev FiniteNumeralNotation := @prose_candidate_P052L021

theorem NumeralPSetBridge (n : ℕ) : FiniteNumeralNotation n = ZFSet.mk (PSet.ofNat.{u} n) := by
  induction n with
  | zero => exact Ordinal.toZFSet_zero
  | succ n ih =>
    change Ordinal.toZFSet ((n + 1 : ℕ) : Ordinal.{u}) =
      insert (ZFSet.mk (PSet.ofNat n)) (ZFSet.mk (PSet.ofNat n))
    rw [Nat.cast_add, Nat.cast_one, Ordinal.toZFSet_add_one]
    exact congrArg (fun x : ZFSet.{u} => insert x x) ih

theorem NumeralSuccessorBridge (n : ℕ) :
    (FiniteNumeralNotation (n + 1) : ZFSet.{u}) = Successor (FiniteNumeralNotation n) := by
  simp [FiniteNumeralNotation, prose_candidate_P052L021, Nat.cast_add,
    Successor, prose_candidate_P051L042]

theorem OmegaMembershipBridge (x : ZFSet.{u}) : x ∈ ZFSet.omega ↔ ∃ n : ℕ, x = FiniteNumeralNotation n := by
  induction x using Quotient.ind with
  | _ p =>
    change (∃ n : ULift ℕ, PSet.Equiv p (PSet.ofNat n.down)) ↔ _
    constructor
    · rintro ⟨⟨n⟩, hn⟩
      exact ⟨n, (ZFSet.sound hn).trans (NumeralPSetBridge n).symm⟩
    · rintro ⟨n, hn⟩
      exact ⟨⟨n⟩, ZFSet.exact (hn.trans (NumeralPSetBridge n))⟩

theorem axiom_P052L026 : ∃ A : ZFSet.{u}, (∅ : ZFSet.{u}) ∈ A ∧ ∀ x ∈ A, Successor x ∈ A :=
  ⟨ZFSet.omega, ZFSet.omega_zero, fun _ h => ZFSet.omega_succ h⟩
abbrev Infinity := @axiom_P052L026

def definition_P052L032 (A : ZFSet.{u}) : Prop := (∅ : ZFSet.{u}) ∈ A ∧ ∀ x ∈ A, Successor x ∈ A
abbrev SuccessorSet := @definition_P052L032

theorem prose_candidate_P052L034 (C : ZFSet.{u}) (hne : C.Nonempty)
    (h : ∀ A ∈ C, SuccessorSet A) : SuccessorSet (ZFSet.sInter C) := by
  refine ⟨(ZFSet.mem_sInter hne).mpr (fun A hA => (h A hA).1), ?_⟩
  intro x hx
  exact (ZFSet.mem_sInter hne).mpr fun A hA => (h A hA).2 x ((ZFSet.mem_sInter hne).mp hx A hA)
abbrev SuccessorSetIntersection := @prose_candidate_P052L034

abbrev definition_P052L034O02 : ZFSet.{u} := ZFSet.omega
abbrev Omega := @definition_P052L034O02

theorem theorem_P052L035 : SuccessorSet (Omega : ZFSet.{u}) ∧ ∀ A : ZFSet.{u}, SuccessorSet A → Omega ⊆ A := by
  refine ⟨⟨ZFSet.omega_zero, fun _ h => ZFSet.omega_succ h⟩, ?_⟩
  intro A hA x hx
  obtain ⟨n, rfl⟩ := (OmegaMembershipBridge x).mp hx
  clear hx
  induction n with
  | zero => simpa [FiniteNumeralNotation, prose_candidate_P052L021] using hA.1
  | succ n ih => rw [NumeralSuccessorBridge]; exact hA.2 _ ih
abbrev OmegaIsLeastSuccessorSet := @theorem_P052L035

theorem OmegaConstructionBridge (A : ZFSet.{u}) (hA : SuccessorSet A) :
    Omega = ZFSet.sInter (ZFSet.sep SuccessorSet (ZFSet.powerset A)) := by
  let C := ZFSet.sep SuccessorSet (ZFSet.powerset A)
  have hmem : A ∈ C := ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr (fun _ h => h), hA⟩
  have hne : C.Nonempty := ⟨A, hmem⟩
  have hc : ∀ B ∈ C, SuccessorSet B := fun _ h => (ZFSet.mem_sep.mp h).2
  apply SetLike.ext
  intro x
  constructor
  · intro hx
    exact (ZFSet.mem_sInter hne).mpr fun B hB => OmegaIsLeastSuccessorSet.2 B (hc B hB) hx
  · intro hx
    have ho : (Omega : ZFSet.{u}) ∈ C := ZFSet.mem_sep.mpr
      ⟨ZFSet.mem_powerset.mpr (OmegaIsLeastSuccessorSet.2 A hA), OmegaIsLeastSuccessorSet.1⟩
    exact (ZFSet.mem_sInter hne).mp hx Omega ho

theorem theorem_P052L039 : ∃! M : ZFSet.{u}, SuccessorSet M ∧ ∀ A, SuccessorSet A → M ⊆ A := by
  refine ⟨Omega, OmegaIsLeastSuccessorSet, ?_⟩
  intro M hM
  exact (hM.2 Omega OmegaIsLeastSuccessorSet.1).antisymm (OmegaIsLeastSuccessorSet.2 M hM.1)
abbrev OmegaUnique := @theorem_P052L039

abbrev prose_candidate_P052L041 := ℕ
abbrev NaturalNumber := @prose_candidate_P052L041

theorem NaturalNumberBridge : Function.Bijective
    (fun n : ℕ => (⟨FiniteNumeralNotation n, (OmegaMembershipBridge _).mpr ⟨n, rfl⟩⟩ :
      {x : ZFSet.{u} // x ∈ Omega})) := by
  constructor
  · intro m n h
    have ho : (m : Ordinal.{u}) = n := Ordinal.toZFSet_injective (congrArg Subtype.val h)
    exact_mod_cast ho
  · rintro ⟨x, hx⟩
    obtain ⟨n, rfl⟩ := (OmegaMembershipBridge x).mp hx
    exact ⟨n, rfl⟩

theorem theorem_P053L013 (x : ZFSet.{u}) : x ⊆ Successor x := fun _ h => ZFSet.mem_insert_of_mem x h
abbrev SubsetSuccessor := @theorem_P053L013

theorem theorem_P053L014 (x : ZFSet.{u}) : x ∈ Successor x := ZFSet.mem_insert x x
abbrev MemberSuccessor := @theorem_P053L014

abbrev definition_P053L015 (α : Type v) (length : Option ℕ) := (length.elim ℕ Fin) → α
abbrev Sequence := @definition_P053L015

abbrev notation_P053L017 (n : ℕ) := (Set.Iic n, (Set.univ : Set ℕ), Set.Ici 1)
abbrev SequenceOperationNotation := @notation_P053L017

theorem SequenceIndexBridge (n k : ℕ) : (k ∈ Set.Iic n ↔ k < n + 1) ∧ (k ∈ Set.Ici 1 ↔ k ≠ 0) := by
  simp [Nat.one_le_iff_ne_zero]

end Halmos.NaiveSetTheory.Section11
