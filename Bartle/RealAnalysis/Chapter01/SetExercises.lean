import Bartle.RealAnalysis.Chapter01.Graphs
import Mathlib.Data.Set.SymmDiff

/-! §1.1, Exercises 1–7. The diagrams are given by their exact planar loci. -/

namespace Bartle.RealAnalysis.Chapter01

open Set
open scoped symmDiff
variable {α : Type*} (A B C : Set α)

theorem exercise_1_1_1 : A ⊆ B ↔ A ∩ B = A := by
  constructor
  · exact fun h => Subset.antisymm inter_subset_left (fun _ hx => ⟨hx,h hx⟩)
  · intro h x hx
    exact (show x ∈ A ∩ B by rw [h]; exact hx).2

theorem exercise_1_1_2 : A \ (B ∩ C) = (A \ B) ∪ (A \ C) :=
  theorem_1_1_4_b A B C

theorem exercise_1_1_3_a : A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := inter_union_distrib_left ..

theorem exercise_1_1_3_b : A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C) := union_inter_distrib_left ..

theorem exercise_1_1_4 (x : α) : x ∈ A ∆ B ↔ (x ∈ A ∨ x ∈ B) ∧ ¬(x ∈ A ∧ x ∈ B) := by
  rw [mem_symmDiff]
  tauto

theorem exercise_1_1_4_a : A ∆ B = (A \ B) ∪ (B \ A) := rfl

theorem exercise_1_1_4_b : A ∆ B = (A ∪ B) \ (A ∩ B) := Set.ext (exercise_1_1_4 A B)

def multiples (n : ℕ) : Set ℕ := {m | ∃ k : ℕ, 0 < k ∧ m = (n+1)*k}

theorem exercise_1_1_5_a : multiples 1 ∩ multiples 2 = multiples 5 := by
  ext m
  change ((∃ k : ℕ, 0 < k ∧ m = 2*k) ∧ (∃ k : ℕ, 0 < k ∧ m = 3*k)) ↔
    ∃ k : ℕ, 0 < k ∧ m = 6*k
  constructor
  · rintro ⟨⟨i,hi,e⟩,⟨j,hj,d⟩⟩
    exact ⟨m/6, by omega, by omega⟩
  · rintro ⟨k,hk,e⟩
    exact ⟨⟨3*k,by omega,by omega⟩,⟨2*k,by omega,by omega⟩⟩

private theorem multiple_lower {n m : ℕ} (h : m ∈ multiples n) : n+1 ≤ m := by
  obtain ⟨k,hk,rfl⟩ := h
  simpa using Nat.mul_le_mul_left (n+1) (show 1 ≤ k from hk)

theorem exercise_1_1_5_b :
    (⋃ n ∈ Ioi (0 : ℕ), multiples n) = Ioi 0 \ {1} ∧
    (⋂ n ∈ Ioi (0 : ℕ), multiples n) = ∅ := by
  constructor
  · ext m
    simp only [mem_iUnion₂, mem_Ioi, mem_sdiff, mem_singleton_iff]
    constructor
    · rintro ⟨n,hn,h⟩
      have := multiple_lower h
      omega
    · rintro ⟨hm,h⟩
      exact ⟨m-1,by omega,1,by decide,by rw [mul_one]; omega⟩
  · apply eq_empty_iff_forall_notMem.mpr
    intro m hm
    have := multiple_lower (mem_iInter₂.mp hm (m+1) (Nat.succ_pos _))
    omega

private def horizontal (a b y : ℝ) : Set (ℝ × ℝ) := {p | a ≤ p.1 ∧ p.1 ≤ b ∧ p.2 = y}

theorem exercise_1_1_6_a :
    (Icc (1 : ℝ) 2 ∪ Icc 3 4) ×ˢ ({1,2} : Set ℝ) =
      horizontal 1 2 1 ∪ horizontal 3 4 1 ∪ horizontal 1 2 2 ∪ horizontal 3 4 2 := by
  ext ⟨x,y⟩
  simp only [horizontal,mem_setOf_eq,mem_prod,mem_union,mem_insert_iff,mem_singleton_iff,mem_Icc]
  tauto

private def vertical (x : ℝ) : Set (ℝ × ℝ) := {p | p.1 = x ∧ 1 ≤ p.2 ∧ p.2 ≤ 3}

theorem exercise_1_1_6_b :
    ({1,2,3} : Set ℝ) ×ˢ Icc (1 : ℝ) 3 = vertical 1 ∪ vertical 2 ∪ vertical 3 := by
  ext ⟨x,y⟩
  simp only [vertical,mem_setOf_eq,mem_prod,mem_union,mem_insert_iff,mem_singleton_iff,mem_Icc]
  tauto

theorem exercise_1_1_7 :
    let I := Icc (-1 : ℝ) 1
    let G : Set (I × I) := {p | (p.1.val)^2 + (p.2.val)^2 = 1}
    ¬definition_1_1_6 G := by
  intro I G h
  have e := (h ⟨0,by norm_num [I]⟩).unique (y₁ := ⟨1,by norm_num [I]⟩)
    (y₂ := ⟨-1,by norm_num [I]⟩) (by norm_num [G]) (by norm_num [G])
  have := congrArg Subtype.val e
  norm_num at this

abbrev IntersectionTest := @exercise_1_1_1
abbrev SecondDeMorgan := @exercise_1_1_2
abbrev DistributeIntersection := @exercise_1_1_3_a
abbrev DistributeUnion := @exercise_1_1_3_b
abbrev ExclusiveShading := @exercise_1_1_4
abbrev SymmetricLobes := @exercise_1_1_4_a
abbrev RemoveOverlap := @exercise_1_1_4_b
abbrev CommonMultiples := @exercise_1_1_5_a
abbrev MultipleFamilies := @exercise_1_1_5_b
abbrev FourHorizontalSegments := @exercise_1_1_6_a
abbrev ThreeVerticalSegments := @exercise_1_1_6_b
abbrev CircleNotFunction := @exercise_1_1_7

end Bartle.RealAnalysis.Chapter01
