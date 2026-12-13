import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Set.Lattice
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Appendix A.2, Exercises A.2.1–3. The first index is always one. -/

namespace Bruckner.ElementaryRealAnalysis.AppendixA

open Set

variable {α : Type*}

theorem p972_l30 (X Y : Set α) : X = Y ↔ X ⊆ Y ∧ Y ⊆ X := by
  exact Set.Subset.antisymm_iff
abbrev EqualityByMutualInclusion := @p972_l30

theorem exercise_A_2_1_a (A B : Set α) : A ∪ B = B ↔ A ⊆ B := by
  exact Set.union_eq_right
abbrev UnionAbsorptionCriterion := @exercise_A_2_1_a

theorem exercise_A_2_1_b (A B : Set α) : A ∩ B = A ↔ A ⊆ B := by
  exact Set.inter_eq_left
abbrev IntersectionAbsorptionCriterion := @exercise_A_2_1_b

theorem exercise_A_2_1_c (A B C : Set α) : (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) := by
  exact Set.union_inter_distrib_right A B C
abbrev IntersectionDistributesOverUnion := @exercise_A_2_1_c

theorem exercise_A_2_1_d (A B C : Set α) : (A ∩ B) ∪ C = (A ∪ C) ∩ (B ∪ C) := by
  exact Set.inter_union_distrib_right A B C
abbrev UnionDistributesOverIntersection := @exercise_A_2_1_d

theorem exercise_A_2_1_e (A B C : Set α) : (A ∪ B) \ C = (A \ C) ∪ (B \ C) := by
  exact Set.union_sdiff_distrib
abbrev SubtractFromUnion := @exercise_A_2_1_e

theorem exercise_A_2_1_f (A B C : Set α) : (A ∩ B) \ C = (A \ C) ∩ (B \ C) := by
  exact Set.sdiff_inter_distrib_right C A B
abbrev SubtractFromIntersection := @exercise_A_2_1_f

theorem exercise_A_2_1_g : {x : ℝ | x ^ 2 + x < 0} = Ioo (-1) 0 := by
  ext x
  rw [Set.mem_setOf, Set.mem_Ioo]
  constructor
  · intro h
    exact ⟨by nlinarith [sq_nonneg (x + 1)], by nlinarith [sq_nonneg x]⟩
  · rintro ⟨hl, hu⟩
    nlinarith [mul_neg_of_neg_of_pos hu (show 0 < x + 1 by linarith)]
abbrev NegativeQuadraticInterval := exercise_A_2_1_g

theorem p967_l12 (x : ℝ) : x ^ 2 + x < 0 ↔ -1 < x ∧ x < 0 := by
  change x ∈ {t : ℝ | t ^ 2 + t < 0} ↔ x ∈ Ioo (-1) 0
  rw [exercise_A_2_1_g]
abbrev QuadraticSetBuilderCriterion := p967_l12

theorem p973_l11 (A : ℕ → Set α) (N : ℕ) (x : α) :
    ((x ∈ ⋃ n ∈ Icc 1 N, A n) ↔ ∃ n ∈ Icc 1 N, x ∈ A n) ∧
    ((x ∈ ⋂ n ∈ Icc 1 N, A n) ↔ ∀ n ∈ Icc 1 N, x ∈ A n) := by
  exact ⟨Set.mem_iUnion₂, Set.mem_iInter₂⟩
abbrev InitialSegmentSetOperations := @p973_l11

private theorem extremalSets (A : ℕ → Set ℝ) (I : Set ℕ) (i j : ℕ)
    (hi : i ∈ I) (hj : j ∈ I) (h : ∀ n ∈ I, A j ⊆ A n ∧ A n ⊆ A i) :
    (⋃ n ∈ I, A n) = A i ∧ (⋂ n ∈ I, A n) = A j := by
  constructor
  · apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨n, hn, hx⟩ := Set.mem_iUnion₂.mp hx
      exact (h n hn).2 hx
    · exact fun _ hx => Set.mem_iUnion₂.mpr ⟨i, hi, hx⟩
  · exact Set.Subset.antisymm (fun _ hx => Set.mem_iInter₂.mp hx j hj)
      (fun _ hx => Set.mem_iInter₂.mpr fun n hn => (h n hn).1 hx)

private theorem smallerReciprocalInterval {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    Ioo (-(1 / (n : ℝ))) (1 / (n : ℝ)) ⊆ Ioo (-(1 / (m : ℝ))) (1 / (m : ℝ)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  have h := one_div_le_one_div_of_le hm' (show (m : ℝ) ≤ n by exact_mod_cast hmn)
  exact Ioo_subset_Ioo (neg_le_neg h) h

private theorem largerIntegerInterval {m n : ℕ} (hmn : m ≤ n) :
    Ioo (-(m : ℝ)) (m : ℝ) ⊆ Ioo (-(n : ℝ)) (n : ℝ) := by
  have h : (m : ℝ) ≤ n := by exact_mod_cast hmn
  exact Ioo_subset_Ioo (neg_le_neg h) h

theorem exercise_A_2_2_a (N : ℕ) (hN : 1 ≤ N) :
    (⋃ n ∈ Icc 1 N, Ioo (-(1 / (n : ℝ))) (1 / (n : ℝ))) = Ioo (-1) 1 ∧
    (⋂ n ∈ Icc 1 N, Ioo (-(1 / (n : ℝ))) (1 / (n : ℝ))) =
      Ioo (-(1 / (N : ℝ))) (1 / (N : ℝ)) := by
  simpa only [Nat.cast_one, div_one] using
    extremalSets (fun n => Ioo (-(1 / (n : ℝ))) (1 / (n : ℝ))) (Icc 1 N) 1 N
      ⟨le_rfl, hN⟩ ⟨hN, le_rfl⟩ fun _ hn =>
        ⟨smallerReciprocalInterval hn.1 hn.2, smallerReciprocalInterval le_rfl hn.1⟩
abbrev FiniteShrinkingIntervals := exercise_A_2_2_a

theorem exercise_A_2_2_b (N : ℕ) (hN : 1 ≤ N) :
    (⋃ n ∈ Icc 1 N, Ioo (-(n : ℝ)) (n : ℝ)) = Ioo (-(N : ℝ)) (N : ℝ) ∧
    (⋂ n ∈ Icc 1 N, Ioo (-(n : ℝ)) (n : ℝ)) = Ioo (-1) 1 := by
  simpa only [Nat.cast_one] using
    extremalSets (fun n => Ioo (-(n : ℝ)) (n : ℝ)) (Icc 1 N) N 1
      ⟨hN, le_rfl⟩ ⟨le_rfl, hN⟩ fun _ hn =>
        ⟨largerIntegerInterval hn.1, largerIntegerInterval hn.2⟩
abbrev FiniteExpandingIntervals := exercise_A_2_2_b

private theorem unitBlock {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ ⌊x⌋₊ ∧ x ∈ Icc (⌊x⌋₊ : ℝ) (⌊x⌋₊ + 1 : ℝ) := by
  exact ⟨Nat.floor_pos.mpr hx, Nat.floor_le (by linarith), (Nat.lt_floor_add_one x).le⟩

theorem exercise_A_2_2_c (N : ℕ) (hN : 1 ≤ N) :
    (⋃ n ∈ Icc 1 N, Icc (n : ℝ) (n + 1 : ℝ)) = Icc 1 (N + 1 : ℝ) ∧
    (⋂ n ∈ Icc 1 N, Icc (n : ℝ) (n + 1 : ℝ)) =
      (if N = 1 then Icc 1 2 else if N = 2 then {2} else ∅) := by
  constructor
  · ext x
    rw [Set.mem_iUnion₂]
    constructor
    · rintro ⟨n, ⟨hn, hnN⟩, h₁, h₂⟩
      exact ⟨(show (1 : ℝ) ≤ n by exact_mod_cast hn).trans h₁,
        by linarith [show (n : ℝ) ≤ N by exact_mod_cast hnN]⟩
    · rintro ⟨hx, hx'⟩
      rcases le_total (N : ℝ) x with h | h
      · exact ⟨N, ⟨hN, le_rfl⟩, h, hx'⟩
      · exact ⟨⌊x⌋₊, ⟨(unitBlock hx).1, Nat.floor_le_of_le h⟩, (unitBlock hx).2⟩
  · have he : (⋂ n ∈ Icc 1 N, Icc (n : ℝ) (n + 1 : ℝ)) = Icc (N : ℝ) 2 := by
      ext x
      rw [Set.mem_iInter₂]
      constructor
      · intro hx
        exact ⟨(hx N ⟨hN, le_rfl⟩).1, by
          have h := (hx 1 ⟨le_rfl, hN⟩).2
          norm_num at h
          exact h⟩
      · rintro ⟨hl, hu⟩ n ⟨hn, hnN⟩
        exact ⟨(show (n : ℝ) ≤ N by exact_mod_cast hnN).trans hl,
          by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]⟩
    rw [he]
    by_cases h₁ : N = 1
    · subst N
      norm_num
    by_cases h₂ : N = 2
    · subst N
      norm_num [Set.Icc_self]
    rw [if_neg h₁, if_neg h₂]
    exact Set.Icc_eq_empty_of_lt (by exact_mod_cast (show 2 < N by omega))
abbrev FiniteAdjacentClosedIntervals := exercise_A_2_2_c

theorem p973_l43 (A : ℕ → Set α) (x : α) :
    ((x ∈ ⋃ n ∈ Ici 1, A n) ↔ ∃ n : ℕ, 1 ≤ n ∧ x ∈ A n) ∧
    ((x ∈ ⋂ n ∈ Ici 1, A n) ↔ ∀ n : ℕ, 1 ≤ n → x ∈ A n) := by
  exact ⟨Set.mem_iUnion₂, Set.mem_iInter₂⟩
abbrev PositiveIndexSetOperations := @p973_l43

theorem exercise_A_2_3_a :
    (⋃ n ∈ Ici (1 : ℕ), Ioo (-(1 / (n : ℝ))) (1 / (n : ℝ))) = Ioo (-1) 1 ∧
    (⋂ n ∈ Ici (1 : ℕ), Ioo (-(1 / (n : ℝ))) (1 / (n : ℝ))) = {0} := by
  constructor
  · ext x
    rw [Set.mem_iUnion₂]
    constructor
    · rintro ⟨n, hn, hx⟩
      simpa only [Nat.cast_one, div_one] using smallerReciprocalInterval (m := 1) le_rfl hn hx
    · intro hx
      exact ⟨1, le_rfl, by simpa only [Nat.cast_one, div_one] using hx⟩
  · ext x
    rw [Set.mem_iInter₂, Set.mem_singleton_iff]
    constructor
    · intro hx
      by_contra h
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr h)
      have hsmall : |x| < 1 / ((n + 1 : ℕ) : ℝ) := abs_lt.mpr (hx (n + 1) (Nat.succ_pos n))
      rw [Nat.cast_add, Nat.cast_one] at hsmall
      exact (not_lt_of_ge hn.le) hsmall
    · rintro rfl n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
      exact ⟨neg_neg_of_pos (one_div_pos.mpr hn'), one_div_pos.mpr hn'⟩
abbrev CountablyShrinkingIntervals := exercise_A_2_3_a

theorem exercise_A_2_3_b :
    (⋃ n ∈ Ici (1 : ℕ), Ioo (-(n : ℝ)) (n : ℝ)) = univ ∧
    (⋂ n ∈ Ici (1 : ℕ), Ioo (-(n : ℝ)) (n : ℝ)) = Ioo (-1) 1 := by
  constructor
  · apply Set.eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    have hpos : (0 : ℝ) < n := (abs_nonneg x).trans_lt hn
    exact Set.mem_iUnion₂.mpr ⟨n, show 0 < n by exact_mod_cast hpos, abs_lt.mp hn⟩
  · ext x
    rw [Set.mem_iInter₂]
    constructor
    · intro h
      simpa only [Nat.cast_one] using h 1 le_rfl
    · intro hx n hn
      exact largerIntegerInterval (m := 1) hn (by simpa only [Nat.cast_one] using hx)
abbrev CountablyExpandingIntervals := exercise_A_2_3_b

theorem exercise_A_2_3_c :
    (⋃ n ∈ Ici (1 : ℕ), Icc (n : ℝ) (n + 1 : ℝ)) = Ici 1 ∧
    (⋂ n ∈ Ici (1 : ℕ), Icc (n : ℝ) (n + 1 : ℝ)) = ∅ := by
  constructor
  · ext x
    rw [Set.mem_iUnion₂]
    constructor
    · rintro ⟨n, hn, hx⟩
      exact (show (1 : ℝ) ≤ n by exact_mod_cast (show 1 ≤ n from hn)).trans hx.1
    · intro hx
      exact ⟨⌊x⌋₊, unitBlock hx⟩
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_gt x
    have h := (Set.mem_iInter₂.mp hx (n + 1) (Nat.succ_pos n)).1
    rw [Nat.cast_add, Nat.cast_one] at h
    linarith
abbrev CountablyAdjacentClosedIntervals := exercise_A_2_3_c

end Bruckner.ElementaryRealAnalysis.AppendixA
