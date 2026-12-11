import Halmos.NaiveSetTheory.Foundation.RemainingAxioms
import Halmos.NaiveSetTheory.Foundation.ContextRules

namespace Halmos.NaiveSetTheory.Section01
open Foundation

def primitive_P010L010 (a b : Nat) : Formula := .member a b
abbrev Membership := @primitive_P010L010

def notation_P010L026 (a b : Nat) : Formula := .equal a b
abbrev SetEquality := @notation_P010L026

def prose_candidate_P011L014 (a b : Nat) : Formula :=
  .universal (.implies (Membership 0 (a+1)) (Membership 0 (b+1)))
abbrev Subset := @prose_candidate_P011L014

def definition_P011L024O02 (a b : Nat) : Formula :=
  .conjunction (Subset a b) (Negation (SetEquality a b))
abbrev ProperSubset := @definition_P011L024O02

theorem MembershipMeaning {D : Type u} (mem : D → D → Prop) (v : Nat → D) (a b : Nat) :
    Interpret mem v (Membership a b) ↔ mem (v a) (v b) := Iff.rfl

theorem SetEqualityMeaning {D : Type u} (mem : D → D → Prop) (v : Nat → D) (a b : Nat) :
    Interpret mem v (SetEquality a b) ↔ v a = v b := Iff.rfl

theorem SubsetMeaning {D : Type u} (mem : D → D → Prop) (v : Nat → D) (a b : Nat) :
    Interpret mem v (Subset a b) ↔ ∀ x, mem x (v a) → mem x (v b) := by
  rfl

theorem ProperSubsetMeaning {D : Type u} (mem : D → D → Prop) (v : Nat → D) (a b : Nat) :
    Interpret mem v (ProperSubset a b) ↔
      (∀ x, mem x (v a) → mem x (v b)) ∧ v a ≠ v b := by
  rfl

/-! Statements are independently encoded formulas; proof objects never define
their own conclusions. Empty source lists certify that these use logic alone. -/
def EqualityReflexiveStatement : Formula := .universal (SetEquality 0 0)
def EqualitySymmetricStatement : Formula :=
  .universal (.universal (.implies (SetEquality 1 0) (SetEquality 0 1)))
def EqualityTransitiveStatement : Formula :=
  .universal (.universal (.universal (.implies
    (.conjunction (SetEquality 2 1) (SetEquality 1 0)) (SetEquality 2 0))))
def SubsetReflexiveStatement : Formula := .universal (Subset 0 0)
def SubsetTransitiveStatement : Formula :=
  .universal (.universal (.universal (.implies
    (.conjunction (Subset 2 1) (Subset 1 0)) (Subset 2 0))))

theorem EqualityReflexiveMeaning {D : Type u} (mem : D → D → Prop) (v : Nat → D) :
    Interpret mem v EqualityReflexiveStatement ↔ ∀ a : D, a = a := Iff.rfl

theorem EqualitySymmetricMeaning {D : Type u} (mem : D → D → Prop) (v : Nat → D) :
    Interpret mem v EqualitySymmetricStatement ↔ ∀ a b : D, a = b → b = a := Iff.rfl

theorem EqualityTransitiveMeaning {D : Type u} (mem : D → D → Prop) (v : Nat → D) :
    Interpret mem v EqualityTransitiveStatement ↔ ∀ a b c : D, a = b ∧ b = c → a = c := Iff.rfl

theorem SubsetReflexiveMeaning {D : Type u} (mem : D → D → Prop) (v : Nat → D) :
    Interpret mem v SubsetReflexiveStatement ↔ ∀ a x, mem x a → mem x a := Iff.rfl

theorem SubsetTransitiveMeaning {D : Type u} (mem : D → D → Prop) (v : Nat → D) :
    Interpret mem v SubsetTransitiveStatement ↔ ∀ a b c,
      (∀ x, mem x a → mem x b) ∧ (∀ x, mem x b → mem x c) →
      ∀ x, mem x a → mem x c := Iff.rfl

def theorem_P011L024 : Derivation [] [] EqualityReflexiveStatement :=
  .universalIntro (.equalityRefl 0)
abbrev EqualityIsReflexive := @theorem_P011L024

def theorem_P011L031 : Derivation [] [] EqualitySymmetricStatement :=
  .universalIntro (.universalIntro (.implicationIntro
    (.equalityElim (i := 1) (j := 0) (p := .equal 0 2)
      (.assumption (List.mem_cons_self ..)) (.equalityRefl 1))))
abbrev EqualityIsSymmetric := @theorem_P011L031

def theorem_P011L027 : Derivation [] [] EqualityTransitiveStatement :=
  .universalIntro (.universalIntro (.universalIntro (.implicationIntro
    (.equalityElim (i := 1) (j := 0) (p := .equal 3 0)
      (.conjunctionRight (p := SetEquality 2 1) (.assumption (List.mem_cons_self ..)))
      (.conjunctionLeft (q := SetEquality 1 0) (.assumption (List.mem_cons_self ..)))))))
abbrev EqualityIsTransitive := @theorem_P011L027

def prose_candidate_P011L022 : Derivation [] [] SubsetReflexiveStatement :=
  .universalIntro (.universalIntro (.implicationIntro (.assumption (by simp))))
abbrev SubsetIsReflexive := @prose_candidate_P011L022

def theorem_P011L025 : Derivation [] [] SubsetTransitiveStatement := by
  apply Derivation.universalIntro
  apply Derivation.universalIntro
  apply Derivation.universalIntro
  apply Derivation.implicationIntro
  apply Derivation.universalIntro
  apply Derivation.implicationIntro
  change Derivation [] [.member 0 3, .conjunction (Subset 3 2) (Subset 2 1)] (.member 0 1)
  have h : Derivation [] [.member 0 3, .conjunction (Subset 3 2) (Subset 2 1)]
      (.conjunction (Subset 3 2) (Subset 2 1)) :=
    .assumption (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  exact .implicationElim (.universalElim 0 (.conjunctionRight h))
    (.implicationElim (.universalElim 0 (.conjunctionLeft h))
      (.assumption (List.mem_cons_self ..)))

abbrev SubsetIsTransitive := @theorem_P011L025

theorem BasicProofsUseNoSource :
    UsedSources EqualityIsReflexive = [] ∧ UsedSources EqualityIsSymmetric = [] ∧
    UsedSources EqualityIsTransitive = [] ∧ UsedSources SubsetIsReflexive = [] ∧
    UsedSources SubsetIsTransitive = [] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

def SubsetAntisymmetricStatement : Formula :=
  .universal (.universal (.implies
    (.conjunction (Subset 1 0) (Subset 0 1)) (SetEquality 1 0)))

theorem SubsetAntisymmetricMeaning {D : Type u} (mem : D → D → Prop) (v : Nat → D) :
    Interpret mem v SubsetAntisymmetricStatement ↔ ∀ a b,
      (∀ x, mem x a → mem x b) ∧ (∀ x, mem x b → mem x a) → a = b := Iff.rfl

def theorem_P011L028 : Derivation [ExtensionSentence] [] SubsetAntisymmetricStatement := by
  apply Derivation.universalIntro
  apply Derivation.universalIntro
  apply Derivation.implicationIntro
  have ax : Derivation [ExtensionSentence] [.conjunction (Subset 1 0) (Subset 0 1)]
      ExtensionSentence := .source (List.mem_cons_self ..)
  have ext : Derivation [ExtensionSentence] [.conjunction (Subset 1 0) (Subset 0 1)]
      (Biconditional (.equal 1 0)
        (.universal (Biconditional (.member 0 2) (.member 0 1)))) :=
    .universalElim 0 (.universalElim 1 ax)
  apply Derivation.implicationElim (.conjunctionRight ext)
  apply Derivation.universalIntro
  apply Derivation.conjunctionIntro
  · apply Derivation.implicationIntro
    have h : Derivation [ExtensionSentence]
        [.member 0 2, .conjunction (Subset 2 1) (Subset 1 2)]
        (.conjunction (Subset 2 1) (Subset 1 2)) :=
      .assumption (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact .implicationElim (.universalElim 0 (.conjunctionLeft h))
      (.assumption (List.mem_cons_self ..))
  · apply Derivation.implicationIntro
    have h : Derivation [ExtensionSentence]
        [.member 0 1, .conjunction (Subset 2 1) (Subset 1 2)]
        (.conjunction (Subset 2 1) (Subset 1 2)) :=
      .assumption (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact .implicationElim (.universalElim 0 (.conjunctionRight h))
      (.assumption (List.mem_cons_self ..))
abbrev SubsetIsAntisymmetric := @theorem_P011L028

theorem AntisymmetryUsesOnlyExtension :
    UsedSources SubsetIsAntisymmetric = [ExtensionSentence] := rfl

theorem AntisymmetrySourcesRegistered :
    SourceTheory (UsedSources SubsetIsAntisymmetric) := by
  rw [AntisymmetryUsesOnlyExtension]
  intro p hp
  have hp' := List.mem_singleton.mp hp
  subst p
  exact .early .extension

def EqualityMutualInclusionStatement : Formula :=
  .universal (.universal (Biconditional (SetEquality 1 0)
    (.conjunction (Subset 1 0) (Subset 0 1))))

theorem EqualityMutualInclusionMeaning {D : Type u} (mem : D → D → Prop) (v : Nat → D) :
    Interpret mem v EqualityMutualInclusionStatement ↔ ∀ a b,
      (a = b ↔ (∀ x, mem x a → mem x b) ∧ (∀ x, mem x b → mem x a)) := by
  simp only [EqualityMutualInclusionStatement, Interpret, InterpretBiconditional,
    SubsetMeaning, SetEqualityMeaning, Extend]

noncomputable def theorem_P011L033 :
    Derivation [ExtensionSentence] [] EqualityMutualInclusionStatement := by
  apply Derivation.universalIntro
  apply Derivation.universalIntro
  apply Derivation.conjunctionIntro
  · apply Derivation.implicationIntro
    apply Derivation.conjunctionIntro
    · apply Derivation.universalIntro
      apply Derivation.implicationIntro
      have eq : Derivation [ExtensionSentence] [.member 0 2, .equal 2 1] (.equal 2 1) :=
        .assumption (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      exact .equalityElim (p := .member 1 0) eq (.assumption (List.mem_cons_self ..))
    · apply Derivation.universalIntro
      apply Derivation.implicationIntro
      have eq : Derivation [ExtensionSentence] [.member 0 1, .equal 2 1] (.equal 2 1) :=
        .assumption (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have back : Derivation [ExtensionSentence] [.member 0 1, .equal 2 1]
          (.implies (.member 0 1) (.member 0 2)) :=
        .equalityElim (p := .implies (.member 1 0) (.member 1 3)) eq
          (.implicationIntro (.assumption (List.mem_cons_self ..)))
      exact .implicationElim back (.assumption (List.mem_cons_self ..))
  · apply Derivation.implicationIntro
    have anti := ClosedInContext SubsetIsAntisymmetric
      [.conjunction (Subset 1 0) (Subset 0 1)]
    exact .implicationElim (.universalElim 0 (.universalElim 1 anti))
      (.assumption (List.mem_cons_self ..))
noncomputable abbrev EqualityIffMutualInclusion := @theorem_P011L033

theorem MutualInclusionUsesOnlyExtension :
    UsedSources EqualityIffMutualInclusion = [ExtensionSentence] := by
  change UsedSources (ClosedInContext SubsetIsAntisymmetric
    [.conjunction (Subset 1 0) (Subset 0 1)]) ++ [] = [ExtensionSentence]
  rw [List.append_nil]
  exact (ClosedInContextSources SubsetIsAntisymmetric _).trans AntisymmetryUsesOnlyExtension

end Halmos.NaiveSetTheory.Section01
