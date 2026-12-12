import Abbott.UnderstandingAnalysis.Chapter01.NumberSystems
import Mathlib.Data.Set.Lattice

/-! Section 1.2: sets and Examples 1.2.1–1.2.2. -/
namespace Abbott.UnderstandingAnalysis.Chapter01

universe u v

abbrev definition_P018L015 := Set
abbrev Sets := @definition_P018L015

theorem notation_P018L019 {α : Type u} (A : Set α) (x : α) : (x ∈ A) ↔ A x := Iff.rfl
abbrev SetMembership := @notation_P018L019

theorem notation_P018L020 {α : Type u} (A : Set α) (x : α) : (x ∉ A) ↔ ¬ (x ∈ A) := Iff.rfl
abbrev SetNonmembership := @notation_P018L020

theorem definition_P018L023 {α : Type u} (A B : Set α) (x : α) :
    x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B := Iff.rfl
abbrev UnionMembership := @definition_P018L023

theorem definition_P018L025 {α : Type u} (A B : Set α) (x : α) :
    x ∈ A ∩ B ↔ x ∈ A ∧ x ∈ B := Iff.rfl
abbrev IntersectionMembership := @definition_P018L025

def example_1_2_1_i : Set ℚ := Set.range (fun n : ℕ+ => ((n : ℕ) : ℚ))
abbrev PositiveNaturalsInRationals := @example_1_2_1_i

def example_1_2_1_ii : Set ℚ :=
  {q | ∃ n : ℕ+, Even (n : ℕ) ∧ (n : ℚ) = q}
abbrev EvenPositiveNaturalsInRationals := @example_1_2_1_ii

def example_1_2_1_iii : Set ℚ := {r | r ^ 2 < 2}
abbrev RationalSquaresBelowTwo := @example_1_2_1_iii

theorem example_P018L035 :
    (1 : ℚ) ∈ RationalSquaresBelowTwo ∧ (4 / 3 : ℚ) ∈ RationalSquaresBelowTwo ∧
    (3 / 2 : ℚ) ∉ RationalSquaresBelowTwo := by
  norm_num [RationalSquaresBelowTwo, example_1_2_1_iii]
abbrev RationalSquareSetExamples := @example_P018L035

theorem EvenNaturalsSubset : EvenPositiveNaturalsInRationals ⊆ PositiveNaturalsInRationals := by
  rintro q ⟨n, _, rfl⟩
  exact ⟨n, rfl⟩

theorem example_P018L040 :
    PositiveNaturalsInRationals ∪ EvenPositiveNaturalsInRationals = PositiveNaturalsInRationals :=
  Set.union_eq_self_of_subset_right EvenNaturalsSubset
abbrev NaturalsUnionEvenNaturals := @example_P018L040

theorem example_P018L042 :
    PositiveNaturalsInRationals ∩ EvenPositiveNaturalsInRationals = EvenPositiveNaturalsInRationals :=
  Set.inter_eq_right.mpr EvenNaturalsSubset
abbrev NaturalsIntersectEvenNaturals := @example_P018L042

theorem example_P018L044a :
    PositiveNaturalsInRationals ∩ RationalSquaresBelowTwo = {1} := by
  ext q
  constructor
  · rintro ⟨⟨n, rfl⟩, hn⟩
    have hnq : ((n : ℕ) : ℚ) ^ 2 < 2 := hn
    have hn' : (n : ℕ) ^ 2 < 2 := by exact_mod_cast hnq
    have hone : (n : ℕ) = 1 := by nlinarith [n.pos]
    simp [hone]
  · intro h
    have hq : q = 1 := h
    subst q
    exact ⟨⟨1, rfl⟩, by norm_num [RationalSquaresBelowTwo, example_1_2_1_iii]⟩
abbrev NaturalSquareSetIntersection := @example_P018L044a

theorem example_P018L044b :
    EvenPositiveNaturalsInRationals ∩ RationalSquaresBelowTwo = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro q ⟨he, hs⟩
  have hq : q = 1 := by
    have hmem := Set.mem_inter (EvenNaturalsSubset he) hs
    rw [example_P018L044a] at hmem
    exact hmem
  rcases he with ⟨n, hn, hnq⟩
  have hone : (n : ℕ) = 1 := by exact_mod_cast hnq.trans hq
  simp [hone] at hn
abbrev EvenNaturalSquareSetIntersection := @example_P018L044b

theorem definition_P018L046 {α : Type u} (A : Set α) :
    A = ∅ ↔ ∀ x, x ∉ A := Set.eq_empty_iff_forall_notMem
abbrev EmptySetCharacterization := @definition_P018L046

theorem definition_P018L047 {α : Type u} (A B : Set α) :
    Disjoint A B ↔ A ∩ B = ∅ := Set.disjoint_iff_inter_eq_empty
abbrev DisjointSetsCharacterization := @definition_P018L047

theorem definition_P019L006 {α : Type u} (A B : Set α) :
    A ⊆ B ↔ ∀ x, x ∈ A → x ∈ B := Iff.rfl
abbrev SubsetCharacterization := @definition_P019L006

theorem definition_P019L008 {α : Type u} (A B : Set α) :
    A = B ↔ A ⊆ B ∧ B ⊆ A :=
  ⟨fun h => h ▸ ⟨Set.Subset.rfl, Set.Subset.rfl⟩, fun h => Set.Subset.antisymm h.1 h.2⟩
abbrev SetEqualityByInclusion := @definition_P019L008

theorem theorem_P019L009 {α : Type u} (A B : Set α) :
    A = B ↔ ∀ x, x ∈ A ↔ x ∈ B := Set.ext_iff
abbrev SetEqualityByMembership := @theorem_P019L009

def example_1_2_2 (n : ℕ+) : Set ℕ+ := Set.Ici n
abbrev NaturalTails := @example_1_2_2

theorem example_P019L017 : NaturalTails 1 = Set.univ := by
  ext n
  simp only [NaturalTails, example_1_2_2, Set.mem_Ici, Set.mem_univ, iff_true]
  exact n.pos
abbrev FirstNaturalTail := @example_P019L017

theorem example_P019L024 (n m : ℕ+) (h : n ≤ m) : NaturalTails m ⊆ NaturalTails n :=
  Set.Ici_subset_Ici.mpr h
abbrev NaturalTailsAreNested := @example_P019L024

theorem definition_P019L041 {α : Type u} {ι : Type v} (A : ι → Set α) (x : α) :
    x ∈ ⋃ i, A i ↔ ∃ i, x ∈ A i := Set.mem_iUnion
abbrev IndexedUnionMembership := @definition_P019L041

theorem example_P019L047 : (⋃ n : ℕ+, NaturalTails n) = NaturalTails 1 := by
  rw [example_P019L017]
  ext x
  simp only [Set.mem_iUnion, NaturalTails, example_1_2_2, Set.mem_Ici, Set.mem_univ, iff_true]
  exact ⟨x, le_rfl⟩
abbrev UnionOfNaturalTails := @example_P019L047

theorem definition_P019L063 {α : Type u} {ι : Type v} (A : ι → Set α) (x : α) :
    x ∈ ⋂ i, A i ↔ ∀ i, x ∈ A i := Set.mem_iInter
abbrev IndexedIntersectionMembership := @definition_P019L063

theorem example_P019L064 (m : ℕ+) : m ∉ NaturalTails (m + 1) := by
  change ¬ ((m : ℕ) + 1 ≤ (m : ℕ))
  omega
abbrev NaturalMissingFromNextTail := @example_P019L064

theorem example_P019L058 : (⋂ n : ℕ+, NaturalTails n) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact example_P019L064 x (Set.mem_iInter.mp hx (x + 1))
abbrev IntersectionOfNaturalTails := @example_P019L058

theorem definition_P019L068 (A : Set ℝ) : Aᶜ = {x : ℝ | x ∉ A} := rfl
abbrev RealSetComplement := @definition_P019L068

theorem theorem_P020L007a {α : Type u} (A B : Set α) : (A ∩ B)ᶜ = Aᶜ ∪ Bᶜ :=
  Set.compl_inter A B
abbrev DeMorganIntersection := @theorem_P020L007a

theorem theorem_P020L007b {α : Type u} (A B : Set α) : (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ :=
  Set.compl_union A B
abbrev DeMorganUnion := @theorem_P020L007b

end Abbott.UnderstandingAnalysis.Chapter01
