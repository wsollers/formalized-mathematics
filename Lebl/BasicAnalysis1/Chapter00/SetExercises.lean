import Mathlib.Data.Set.Lattice
import Mathlib.Data.Set.SymmDiff
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Tauto

/-! §0.3.6. Set computations and the empty-index convention. -/

namespace Lebl.BasicAnalysis1.Chapter00

open Set
open scoped symmDiff

variable {α ι : Type*}

theorem exercise_0_3_6_a (A B C : Set α) :
    A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := Set.inter_union_distrib_left A B C

abbrev IntersectionDistributesOverUnion := @exercise_0_3_6_a

theorem exercise_0_3_6_b (A B C : Set α) :
    A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C) := Set.union_inter_distrib_left A B C

abbrev UnionDistributesOverIntersection := @exercise_0_3_6_b

abbrev p020_l20 (A B : Set α) := A ∆ B

abbrev SymmetricDifference := @p020_l20

/- The shaded (`#`) regions are the two outer crescents.

          A       B
       .-----.-----.
      / ### / \ ### \
     ( ####(   )#### )
      \ ### \ / ### /
       '-----'-----'
-/
theorem exercise_0_3_7_a (A B : Set α) (x : α) :
    (x ∈ A → x ∉ B → x ∈ A ∆ B) ∧ (x ∉ A → x ∈ B → x ∈ A ∆ B) ∧
    (x ∈ A → x ∈ B → x ∉ A ∆ B) ∧ (x ∉ A → x ∉ B → x ∉ A ∆ B) := by
  simp only [mem_symmDiff]
  tauto

abbrev SymmetricDifferenceRegions := @exercise_0_3_7_a

theorem exercise_0_3_7_b (A B : Set α) : A ∆ B = (A \ B) ∪ (B \ A) :=
  Set.symmDiff_def A B

abbrev UnionOfTwoDifferences := @exercise_0_3_7_b

theorem exercise_0_3_7_c (A B : Set α) : A ∆ B = (A ∪ B) \ (A ∩ B) := by
  ext x
  simp only [mem_symmDiff, mem_union, mem_inter_iff, mem_sdiff]
  tauto

abbrev UnionMinusOverlap := @exercise_0_3_7_c

def p020_l25 (n : ℕ) := {x : ℕ | ∃ k : ℕ, 1 ≤ k ∧ x = (n + 1) * k}

abbrev PositiveMultiplesOfSuccessor := p020_l25

theorem exercise_0_3_8_a :
    p020_l25 1 ∩ p020_l25 2 = {x : ℕ | ∃ k : ℕ, 1 ≤ k ∧ x = 6 * k} := by
  ext x
  constructor
  · rintro ⟨⟨a, ha, ea⟩, ⟨b, hb, eb⟩⟩
    refine ⟨x / 6, ?_, ?_⟩ <;> omega
  · rintro ⟨k, hk, rfl⟩
    exact ⟨⟨3*k, by omega, by omega⟩, ⟨2*k, by omega, by omega⟩⟩

abbrev CommonMultiplesOfTwoAndThree := exercise_0_3_8_a

theorem exercise_0_3_8_b : (⋃ n : ℕ, ⋃ (_ : 1 ≤ n), p020_l25 n) = Ici 2 := by
  ext x
  rw [mem_iUnion₂, mem_Ici]
  constructor
  · rintro ⟨n, hn, k, hk, rfl⟩
    exact le_trans (by omega : 2 ≤ n + 1) (Nat.le_mul_of_pos_right _ hk)
  · intro hx
    exact ⟨x - 1, by omega, 1, le_rfl, by rw [Nat.mul_one]; omega⟩

abbrev AllIntegersFromTwo := exercise_0_3_8_b

theorem exercise_0_3_8_c : (⋂ n : ℕ, ⋂ (_ : 1 ≤ n), p020_l25 n) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨k, hk, he⟩ := mem_iInter₂.mp hx (x + 1) (by omega)
  have h := Nat.le_mul_of_pos_right (x + 1 + 1) hk
  omega

abbrev NoUniversalPositiveMultiple := exercise_0_3_8_c

theorem exercise_0_3_26_counterexample :
    let B : Empty → Set Unit := fun _ => ∅
    (∅ : Set Unit) \ (⋃ i, B i) ≠ (⋂ i, (∅ : Set Unit) \ B i) := by
  intro B h
  have ht : () ∈ (⋂ i, (∅ : Set Unit) \ B i) := mem_iInter.mpr fun i => i.elim
  rw [← h] at ht
  exact ht.1

abbrev EmptyIndexBreaksRelativeUnionLaw := exercise_0_3_26_counterexample

theorem exercise_0_3_26_corrected [Nonempty ι] (A : Set α) (B : ι → Set α) :
    A \ (⋃ i, B i) = ⋂ i, A \ B i := Set.sdiff_iUnion A B

abbrev DifferenceOfNonemptyIndexedUnion := @exercise_0_3_26_corrected

theorem exercise_0_3_26_inter (A : Set α) (B : ι → Set α) :
    A \ (⋂ i, B i) = ⋃ i, A \ B i := Set.sdiff_iInter A B

abbrev DifferenceOfAnyIndexedIntersection := @exercise_0_3_26_inter

end Lebl.BasicAnalysis1.Chapter00
