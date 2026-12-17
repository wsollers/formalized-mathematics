import Lebl.BasicAnalysis1.Chapter00.Arithmetic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Set.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

/-! §0.3.5 and Exercises 9 and 12. For a set given by its own type `A`,
the type of all subsets is `Set A`. For an ambient subset use `𝒫`. -/

namespace Lebl.BasicAnalysis1.Chapter00

open Cardinal Function Set

variable {α : Type*}

abbrev definition_0_3_33 (A : Set α) := 𝒫 A

abbrev AllSubsets := @definition_0_3_33

theorem exercise_0_3_9_a : 𝒫 (∅ : Set α) = {∅} := powerset_empty

abbrev PowerSetOfEmpty := @exercise_0_3_9_a

theorem exercise_0_3_9_b : 𝒫 ({1} : Set ℕ) = {∅, {1}} := powerset_singleton 1

abbrev PowerSetOfOne := exercise_0_3_9_b

theorem exercise_0_3_9_c : 𝒫 ({1,2} : Set ℕ) = {∅, {1}, {2}, {1,2}} := by
  rw [powerset_insert, powerset_singleton, image_insert_eq, image_singleton, insert_empty_eq]
  ext s
  simp only [mem_union, mem_insert_iff, mem_singleton_iff]
  change (s = ∅ ∨ s = {2}) ∨ s = {1} ∨ s = {1,2} ↔ _
  tauto

abbrev PowerSetOfTwo := exercise_0_3_9_c

theorem exercise_0_3_9_d :
    𝒫 ({1,2,3,4} : Set ℕ) =
      {∅, {4}, {3}, {3,4}, {2}, {2,4}, {2,3}, {2,3,4},
        {1}, {1,4}, {1,3}, {1,3,4}, {1,2}, {1,2,4}, {1,2,3}, {1,2,3,4}} := by
  simp only [powerset_insert, powerset_singleton, image_insert_eq, image_singleton,
    insert_empty_eq, insert_union, singleton_union]

abbrev PowerSetOfFour := exercise_0_3_9_d

theorem exercise_0_3_12 (A : Set α) (h : A.Finite) (n : ℕ) (hn : A.ncard = n) :
    (𝒫 A).Finite ∧ (𝒫 A).ncard = 2 ^ n :=
  ⟨h.powerset, by rw [ncard_powerset A h, hn]⟩

abbrev FinitePowerSetSize := @exercise_0_3_12

theorem p019_l20 :
    ({1,2} : Set ℕ).ncard = 2 ∧ (𝒫 ({1,2} : Set ℕ)).ncard = 4 ∧ 4 = (2 : ℕ) ^ 2 := by
  have h := Set.ncard_pair (show (1 : ℕ) ≠ 2 by decide)
  exact ⟨h, (exercise_0_3_12 _ ((finite_singleton (2 : ℕ)).insert 1) 2 h).2, rfl⟩

abbrev TwoPointsFourSubsets := p019_l20

theorem p019_l43 (A : Type*) : Injective (fun a : A => ({a} : Set A)) :=
  Set.singleton_injective

abbrev SingletonInjection := p019_l43

theorem p019_l52 (g : α → Set α) : {x | x ∉ g x} ∉ range g := by
  rintro ⟨a, ha⟩
  have bad : a ∈ g a ↔ a ∉ g a := Set.ext_iff.mp ha a
  have hn : a ∉ g a := fun h => bad.mp h h
  exact hn (bad.mpr hn)

abbrev DiagonalSubsetOmitted := @p019_l52

theorem theorem_0_3_34 (A : Type*) :
    #A < #(Set A) ∧ ∀ g : A → Set A, ¬ Surjective g := by
  have miss (g : A → Set A) : ¬ Surjective g := fun h => p019_l52 g (h _)
  refine ⟨lt_of_le_of_ne (mk_le_of_injective (p019_l43 A)) ?_, miss⟩
  intro he
  obtain ⟨e⟩ := Cardinal.eq.mp he
  exact miss e e.surjective

abbrev CantorPowerSetTheorem := theorem_0_3_34

theorem p019_l31 (A : Set α) (h : A.Finite) : A.ncard < (𝒫 A).ncard := by
  rw [ncard_powerset A h]
  exact exercise_0_3_11 _

abbrev FinitePowerSetStrictGrowth := @p019_l31

theorem p019_l63 : Uncountable (Set ℕ+) ∧ Uncountable ℝ :=
  ⟨aleph0_lt_mk_iff.mp (mk_pnat.symm.trans_lt (theorem_0_3_34 ℕ+).1), inferInstance⟩

abbrev UncountablePowerSetAndReals := p019_l63

def powerTower : ℕ → Type
  | 0 => ℕ+
  | n + 1 => Set (powerTower n)

theorem p019_l67 :
    StrictMono (fun n => #(powerTower n)) ∧ ∀ n, Infinite (powerTower n) := by
  have mono : StrictMono (fun n => #(powerTower n)) :=
    strictMono_nat_of_lt_succ fun n => (theorem_0_3_34 (powerTower n)).1
  exact ⟨mono, fun n => Cardinal.infinite_iff.mpr
    (mk_pnat.symm.trans_le (mono.monotone (Nat.zero_le n)))⟩

abbrev StrictInfinitePowerTower := p019_l67

end Lebl.BasicAnalysis1.Chapter00
