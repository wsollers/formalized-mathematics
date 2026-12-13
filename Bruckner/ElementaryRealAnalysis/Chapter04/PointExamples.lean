import Bruckner.ElementaryRealAnalysis.Chapter04.Points
import Mathlib.Topology.Order.IntermediateValue

/-! Examples 4.2, 4.4, 4.6 and 4.8. The book assumes distinct ordered endpoints. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter04

open Set

variable {a b : ℝ}

theorem example_4_2_1 (a b : ℝ) : interior (Ioo a b) = Ioo a b := by
  exact isOpen_Ioo.interior_eq

abbrev InteriorOfOpenRealInterval := example_4_2_1

theorem example_4_2_2 (a b : ℝ) : interior (Icc a b) = Ioo a b := by
  exact interior_Icc

abbrev InteriorOfClosedRealInterval := example_4_2_2

theorem example_4_2_5 :
    interior RationalPoints = ∅ ∧
      ∀ a b : ℝ, a < b → (Ioo a b ∩ RationalPoints).Nonempty ∧
        (Ioo a b ∩ RationalPointsᶜ).Nonempty := by
  have hi : Dense RationalPointsᶜ := dense_irrational
  refine ⟨interior_eq_empty_iff_dense_compl.mpr hi, fun a b hab => ?_⟩
  obtain ⟨q, hq, hq'⟩ := Chapter01.theorem_1_15.exists_between hab
  obtain ⟨r, hr, hr'⟩ := hi.exists_between hab
  exact ⟨⟨q, hq', hq⟩, ⟨r, hr', hr⟩⟩

abbrev RationalInteriorAndTwoDenseParts := example_4_2_5

theorem example_4_2_3 : interior CountingPoints = ∅ := by
  have h : CountingPoints ⊆ RationalPoints := by
    rintro _ ⟨n, rfl⟩
    exact ⟨(n : ℚ) + 1, by simp⟩
  apply eq_empty_of_subset_empty
  rw [← example_4_2_5.1]
  exact interior_mono h

abbrev CountingPointsHaveEmptyInterior := example_4_2_3

theorem example_4_2_4 : interior (Set.univ : Set ℝ) = univ := by
  exact interior_univ

abbrev InteriorOfRealLine := example_4_2_4

theorem p243_l06 (hab : a < b) :
    (Ioo a b).Infinite ∧ (Icc a b).Infinite ∧ CountingPoints.Infinite := by
  have h : (Ioo a b).Infinite := by
    simpa only [univ_inter] using
      (Chapter01.exercise_1_9_1 univ).mp dense_univ a b hab
  refine ⟨h, h.mono Ioo_subset_Icc_self, infinite_range_of_injective ?_⟩
  intro m n he
  exact Nat.cast_injective (add_right_cancel he : (m : ℝ) = (n : ℝ))

abbrev InfinitelyManyIntervalAndCountingPoints := @p243_l06

theorem example_4_6_1 (hab : a < b) : derivedSet (Ioo a b) = Icc a b := by
  have h : Perfect (closure (Ioo a b)) := isOpen_Ioo.perfect_closure
  exact (derivedSet_closure _).symm.trans
    ((perfect_iff_eq_derivedSet.mp h).symm.trans (closure_Ioo hab.ne))

abbrev DerivedOpenRealInterval := @example_4_6_1

theorem example_4_6_2 (hab : a < b) :
    (∀ x : ℝ, x ∈ derivedSet (Ioo a b) ↔ a ≤ x ∧ x ≤ b) ∧
      derivedSet (Icc a b) = Icc a b := by
  refine ⟨fun x => by rw [example_4_6_1 hab, mem_Icc], ?_⟩
  rw [← closure_Ioo hab.ne, derivedSet_closure, example_4_6_1 hab, closure_Ioo hab.ne]

abbrev ExactIntervalAccumulationCriterion := @example_4_6_2

theorem example_4_6_3 : derivedSet CountingPoints = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (x + 1)
  have h := (definition_4_5 CountingPoints x).mp hx 1 zero_lt_one
  apply h
  refine ((Finset.range N).finite_toSet.image (fun n : ℕ => (n : ℝ) + 1)).subset ?_
  rintro _ ⟨hy, n, rfl⟩
  refine ⟨n, ?_, rfl⟩
  have hn : (n : ℝ) < (N : ℝ) := by linarith [hy.2]
  exact Finset.mem_range.mpr (Nat.cast_lt.mp hn)

abbrev CountingPointsHaveNoAccumulation := example_4_6_3

theorem example_4_6_4 : derivedSet (Set.univ : Set ℝ) = univ := by
  exact (perfect_iff_eq_derivedSet.mp (PerfectSpace.univ_perfect ℝ)).symm

abbrev DerivedRealLine := example_4_6_4

theorem example_4_6_5 : derivedSet RationalPoints = univ := by
  rw [← derivedSet_closure, show closure RationalPoints = univ from Chapter01.theorem_1_15.closure_eq,
    example_4_6_4]

abbrev EveryRealAccumulatesRationals := example_4_6_5

theorem example_4_4_1 (a b : ℝ) : Ioo a b \ derivedSet (Ioo a b) = ∅ := by
  exact sdiff_eq_empty.mpr (preperfect_iff_subset_derivedSet.mp isOpen_Ioo.preperfect)

abbrev NoIsolatedOpenIntervalPoints := example_4_4_1

theorem example_4_4_2 (hab : a < b) : Icc a b \ derivedSet (Icc a b) = ∅ := by
  rw [(example_4_6_2 hab).2, sdiff_self]

abbrev NoIsolatedClosedIntervalPoints := @example_4_4_2

theorem example_4_4_3 : CountingPoints \ derivedSet CountingPoints = CountingPoints := by
  rw [example_4_6_3, sdiff_empty]

abbrev AllCountingPointsIsolated := example_4_4_3

theorem example_4_4_4 : (Set.univ : Set ℝ) \ derivedSet univ = ∅ := by
  rw [example_4_6_4, sdiff_self]

abbrev NoIsolatedRealPoints := example_4_4_4

theorem example_4_4_5 : RationalPoints \ derivedSet RationalPoints = ∅ := by
  rw [example_4_6_5, sdiff_univ]

abbrev NoIsolatedRationalPoints := example_4_4_5

theorem example_4_8_1 (hab : a < b) : frontier (Ioo a b) = {a, b} := by
  exact frontier_Ioo hab

abbrev OpenIntervalBoundaryPair := @example_4_8_1

theorem example_4_8_2 (hab : a < b) : frontier (Icc a b) = {a, b} := by
  exact frontier_Icc hab.le

abbrev ClosedIntervalBoundaryPair := @example_4_8_2

theorem example_4_8_3 : frontier CountingPoints = CountingPoints := by
  rw [frontier, example_4_2_3, sdiff_empty, closure_eq_self_union_derivedSet,
    example_4_6_3, union_empty]

abbrev CountingPointsAreTheirBoundary := example_4_8_3

theorem example_4_8_4 : frontier (Set.univ : Set ℝ) = ∅ := by
  exact frontier_univ

abbrev EmptyBoundaryOfRealLine := example_4_8_4

theorem example_4_8_5 : frontier RationalPoints = univ := by
  rw [frontier, example_4_2_5.1, sdiff_empty]
  exact Chapter01.theorem_1_15.closure_eq

abbrev RationalBoundaryIsRealLine := example_4_8_5

end Bruckner.ElementaryRealAnalysis.Chapter04
