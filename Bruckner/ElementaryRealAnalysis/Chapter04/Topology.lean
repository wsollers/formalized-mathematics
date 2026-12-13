import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.DenselyOrdered

/-! ## §4.4 — Open and closed subsets of the line

In the interval constructions, index `n` denotes term number `n + 1`. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter04

open Set

theorem theorem_4_16 (A : Set ℝ) : IsOpen A ↔ IsClosed Aᶜ := by
  exact isClosed_compl_iff.symm

abbrev OpenIffComplementClosed := theorem_4_16

theorem theorem_4_17_1 : IsOpen (∅ : Set ℝ) ∧ IsOpen (Set.univ : Set ℝ) := by
  exact ⟨isOpen_empty, isOpen_univ⟩

abbrev EmptyAndWholeLineOpen := theorem_4_17_1

theorem theorem_4_17_2 (S : Set (Set ℝ)) (hS : S.Finite) (h : ∀ U ∈ S, IsOpen U) :
    IsOpen (⋂₀ S) := by
  exact hS.isOpen_sInter h

abbrev FiniteIntersectionOpen := theorem_4_17_2

theorem theorem_4_17_3 (S : Set (Set ℝ)) (h : ∀ U ∈ S, IsOpen U) : IsOpen (⋃₀ S) := by
  exact isOpen_sUnion h

abbrev ArbitraryUnionOpen := theorem_4_17_3

theorem theorem_4_17_4 (A : Set ℝ) (h : IsOpen A) : IsClosed Aᶜ := by
  exact (theorem_4_16 A).mp h

abbrev OpenSetHasClosedComplement := theorem_4_17_4

theorem theorem_4_18_1 : IsClosed (∅ : Set ℝ) ∧ IsClosed (Set.univ : Set ℝ) := by
  exact ⟨isClosed_empty, isClosed_univ⟩

abbrev EmptyAndWholeLineClosed := theorem_4_18_1

theorem theorem_4_18_2 (S : Set (Set ℝ)) (hS : S.Finite) (h : ∀ F ∈ S, IsClosed F) :
    IsClosed (⋃₀ S) := by
  rw [sUnion_eq_biUnion]
  exact hS.isClosed_biUnion (f := fun F => F) h

abbrev FiniteUnionClosed := theorem_4_18_2

theorem theorem_4_18_3 (S : Set (Set ℝ)) (h : ∀ F ∈ S, IsClosed F) :
    IsClosed (⋂₀ S) := by
  exact isClosed_sInter h

abbrev ArbitraryIntersectionClosed := theorem_4_18_3

theorem theorem_4_18_4 (A : Set ℝ) (h : IsClosed A) : IsOpen Aᶜ := by
  exact h.isOpen_compl

abbrev ClosedSetHasOpenComplement := theorem_4_18_4

theorem exercise_4_4_1 :
    (IsOpen (∅ : Set ℝ) ∧ IsClosed (∅ : Set ℝ)) ∧
    (IsOpen (Set.univ : Set ℝ) ∧ IsClosed (Set.univ : Set ℝ)) := by
  exact ⟨⟨theorem_4_17_1.1, theorem_4_18_1.1⟩, ⟨theorem_4_17_1.2, theorem_4_18_1.2⟩⟩

abbrev EmptyAndWholeLineClopen := exercise_4_4_1

theorem exercise_4_4_2 (S : Set (Set ℝ)) (h : ∀ U ∈ S, IsOpen U) : IsOpen (⋃₀ S) := by
  exact theorem_4_17_3 S h

abbrev OpenUnionExercise := exercise_4_4_2

theorem exercise_4_4_3 (S : Set (Set ℝ)) (h : ∀ F ∈ S, IsClosed F) :
    IsClosed (⋂₀ S) := by
  exact theorem_4_18_3 S h

abbrev ClosedIntersectionExercise := exercise_4_4_3

private lemma halfOpenNeither : ¬ IsOpen (Ico (0 : ℝ) 1) ∧ ¬ IsClosed (Ico (0 : ℝ) 1) := by
  constructor
  · intro h
    have hz : (0 : ℝ) ∈ interior (Ico (0 : ℝ) 1) := by
      rw [h.interior_eq]
      exact ⟨le_rfl, zero_lt_one⟩
    rw [interior_Ico] at hz
    exact (lt_irrefl _ hz.1)
  · exact fun h => not_le.mpr zero_lt_one (isClosed_Ico_iff.mp h)

/-- The left endpoint survives the intersection; the right one never enters it.
The range has to be infinite, since otherwise 4.17(2) would apply. -/
theorem exercise_4_4_4 :
    ∃ G : ℕ → Set ℝ, (∀ n, IsOpen (G n)) ∧ (range G).Infinite ∧
      (⋂ n, G n) = Ico 0 1 ∧ ¬ IsOpen (⋂ n, G n) ∧ ¬ IsClosed (⋂ n, G n) := by
  let G (n : ℕ) := Ioo (-(1 / ((n : ℝ) + 1))) 1
  have hG : ∀ n, IsOpen (G n) := fun _ => isOpen_Ioo
  have he : (⋂ n, G n) = Ico 0 1 := by
    ext x
    rw [mem_iInter]
    constructor
    · intro hx
      refine ⟨le_of_not_gt fun h => ?_, (hx 0).2⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.mpr h)
      linarith only [hn, (hx n).1]
    · intro hx n
      exact ⟨lt_of_lt_of_le (neg_lt_zero.mpr (by positivity)) hx.1, hx.2⟩
  refine ⟨G, hG, ?_, he, by rw [he]; exact halfOpenNeither⟩
  intro hfin
  have ho := theorem_4_17_2 (range G) hfin (forall_mem_range.mpr hG)
  rw [sInter_range, he] at ho
  exact halfOpenNeither.1 ho

abbrev OpenSequenceWithNeitherOpenNorClosedIntersection := exercise_4_4_4

/-- Approach the missing endpoint from below. Finiteness would force closedness
by 4.18(2), contrary to the missing limit point. -/
theorem exercise_4_4_5 :
    ∃ F : ℕ → Set ℝ, (∀ n, IsClosed (F n)) ∧ (range F).Infinite ∧
      (⋃ n, F n) = Ico 0 1 ∧ ¬ IsOpen (⋃ n, F n) ∧ ¬ IsClosed (⋃ n, F n) := by
  let F (n : ℕ) := Icc 0 (1 - 1 / ((n : ℝ) + 1))
  have hF : ∀ n, IsClosed (F n) := fun _ => isClosed_Icc
  have he : (⋃ n, F n) = Ico 0 1 := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨hn.1, hn.2.trans_lt (sub_lt_self _ (by positivity))⟩
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx.2)
      exact ⟨n, hx.1, by linarith only [hn]⟩
  refine ⟨F, hF, ?_, he, by rw [he]; exact halfOpenNeither⟩
  intro hfin
  have hc := theorem_4_18_2 (range F) hfin (forall_mem_range.mpr hF)
  rw [sUnion_range, he] at hc
  exact halfOpenNeither.2 hc

abbrev ClosedSequenceWithNeitherOpenNorClosedUnion := exercise_4_4_5

/-- Note 76: the intersection description is Mathlib's definition of closure. -/
theorem note_4_4_6 (E : Set ℝ) :
    closure E = ⋂₀ {F : Set ℝ | IsClosed F ∧ E ⊆ F} := by
  rfl

abbrev ClosureAsIntersectionOfClosedSupersets := note_4_4_6

theorem exercise_4_4_6 (E : Set ℝ) :
    IsLeast {F : Set ℝ | IsClosed F ∧ E ⊆ F} (closure E) := by
  refine ⟨⟨isClosed_closure, subset_closure⟩, ?_⟩
  intro F hF
  rw [note_4_4_6]
  exact sInter_subset_of_mem hF

abbrev ClosureIsLeastClosedSuperset := exercise_4_4_6

/-- Note 77: the dual union is exactly Mathlib's interior. -/
theorem note_4_4_7 (E : Set ℝ) :
    interior E = ⋃₀ {U : Set ℝ | IsOpen U ∧ U ⊆ E} := by
  rfl

abbrev InteriorAsUnionOfOpenSubsets := note_4_4_7

theorem exercise_4_4_7 (E : Set ℝ) :
    IsGreatest {U : Set ℝ | IsOpen U ∧ U ⊆ E} (interior E) := by
  refine ⟨⟨isOpen_interior, interior_subset⟩, ?_⟩
  intro U hU
  rw [note_4_4_7]
  exact subset_sUnion_of_mem hU

abbrev InteriorIsGreatestOpenSubset := exercise_4_4_7

theorem exercise_4_4_10 :
    (∃ G : ℕ → Set ℝ, (∀ n, IsOpen (G n)) ∧ (⋂ n, G n) = Icc 0 1) ∧
    ¬ ∃ G : ℕ → Set ℝ, (∀ n, IsOpen (G n)) ∧ (⋃ n, G n) = Icc 0 1 := by
  constructor
  · refine ⟨fun n => Ioo (-(1 / ((n : ℝ) + 1))) (1 + 1 / ((n : ℝ) + 1)),
      fun _ => isOpen_Ioo, ?_⟩
    ext x
    rw [mem_iInter]
    constructor
    · intro hx
      refine ⟨le_of_not_gt fun h => ?_, le_of_not_gt fun h => ?_⟩
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.mpr h)
        linarith only [hn, (hx n).1]
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
        linarith only [hn, (hx n).2]
    · intro hx n
      exact ⟨lt_of_lt_of_le (neg_lt_zero.mpr (by positivity)) hx.1,
        hx.2.trans_lt (lt_add_of_pos_right _ (by positivity))⟩
  · rintro ⟨G, hG, he⟩
    have ho := isOpen_iUnion hG
    rw [he] at ho
    have hz : (0 : ℝ) ∈ interior (Icc (0 : ℝ) 1) := by
      rw [ho.interior_eq]
      exact ⟨le_rfl, zero_le_one⟩
    rw [interior_Icc] at hz
    exact lt_irrefl _ hz.1

abbrev ClosedUnitIntervalOpenIntersectionNotUnion := exercise_4_4_10

theorem exercise_4_4_11 :
    (∃ F : ℕ → Set ℝ, (∀ n, IsClosed (F n)) ∧ (⋃ n, F n) = Ioo 0 1) ∧
    ¬ ∃ F : ℕ → Set ℝ, (∀ n, IsClosed (F n)) ∧ (⋂ n, F n) = Ioo 0 1 := by
  constructor
  · refine ⟨fun n => Icc (1 / ((n : ℝ) + 1)) (1 - 1 / ((n : ℝ) + 1)),
      fun _ => isClosed_Icc, ?_⟩
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨lt_of_lt_of_le (by positivity) hn.1, hn.2.trans_lt (sub_lt_self _ (by positivity))⟩
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hx.1 (sub_pos.mpr hx.2))
      exact ⟨n, (lt_min_iff.mp hn).1.le, by linarith only [(lt_min_iff.mp hn).2]⟩
  · rintro ⟨F, hF, he⟩
    have hc := isClosed_iInter hF
    rw [he] at hc
    exact not_le.mpr zero_lt_one (isClosed_Ioo_iff.mp hc)

abbrev OpenUnitIntervalClosedUnionNotIntersection := exercise_4_4_11

end Bruckner.ElementaryRealAnalysis.Chapter04
