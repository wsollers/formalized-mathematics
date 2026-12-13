import Bruckner.ElementaryRealAnalysis.Chapter01.NumberSystems
import Bruckner.ElementaryRealAnalysis.Chapter04.PointExamples
import Mathlib.Topology.Connected.Clopen

/-! §§4.3.1–2. The point criteria are equivalent to the ambient topology on ℝ. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter04

open Set

variable {a b : ℝ}

theorem p249_l08 (m n : ℕ+) :
    ((m + n : ℕ+) : ℕ) = (m : ℕ) + n ∧
    ((m * n : ℕ+) : ℕ) = (m : ℕ) * n ∧
    (¬ ∃ k : ℕ+, (k : ℕ) + 3 = 2) ∧ (¬ ∃ k : ℕ+, 2 * (k : ℕ) = 3) := by
  obtain ⟨hs, hp, _⟩ := Chapter01.p024_l24 m n
  refine ⟨hs, hp, ?_, ?_⟩ <;> rintro ⟨k, hk⟩ <;> omega

abbrev CountingClosureAndFailedInverseOperations := p249_l08

theorem definition_4_9 (E : Set ℝ) : IsClosed E ↔ derivedSet E ⊆ E := by
  exact isClosed_iff_derivedSet_subset E

abbrev ClosedByAccumulation := definition_4_9

theorem p249_l17 (E : Set ℝ) :
    (¬ IsClosed E ↔ ∃ x ∈ derivedSet E, x ∉ E) ∧ (derivedSet E = ∅ → IsClosed E) := by
  rw [definition_4_9, Set.not_subset]
  refine ⟨Iff.rfl, ?_⟩
  intro h
  rw [h]
  exact empty_subset E

abbrev ClosednessObstructionAndVacuousCase := p249_l17

theorem example_4_10_1 : IsClosed (∅ : Set ℝ) := by
  exact isClosed_empty

abbrev EmptyRealSetClosed := example_4_10_1

theorem example_4_10_2 (hab : a < b) : ¬ IsClosed (Ioo a b) := by
  apply (p249_l17 _).1.mpr
  rw [example_4_6_1 hab]
  exact ⟨a, left_mem_Icc.mpr hab.le, fun h => lt_irrefl _ h.1⟩

abbrev NondegenerateOpenIntervalNotClosed := @example_4_10_2

theorem example_4_10_3 (a b : ℝ) : IsClosed (Icc a b) := by
  exact isClosed_Icc

abbrev ClosedRealIntervalIsClosed := example_4_10_3

theorem example_4_10_4 : IsClosed CountingPoints := by
  exact (p249_l17 _).2 example_4_6_3

abbrev CountingPointsClosed := example_4_10_4

theorem example_4_10_5 : IsClosed (Set.univ : Set ℝ) := by
  exact isClosed_univ

abbrev WholeRealLineClosed := example_4_10_5

theorem example_4_10_6 : ¬ IsClosed RationalPoints := by
  obtain ⟨x, hx⟩ := (show Dense RationalPointsᶜ from dense_irrational).nonempty
  exact (p249_l17 _).1.mpr ⟨x, by rw [example_4_6_5]; exact mem_univ _, hx⟩

abbrev RationalPointsNotClosed := example_4_10_6

theorem definition_4_11 (E : Set ℝ) : closure E = E ∪ derivedSet E := by
  exact closure_eq_self_union_derivedSet E

abbrev ClosureByAdjoiningAccumulationPoints := definition_4_11

theorem p250_l18 (hab : a < b) :
    closure (Ioo a b) = Icc a b ∧ closure (Icc a b) = Icc a b ∧
    closure CountingPoints = CountingPoints ∧ closure RationalPoints = univ := by
  exact ⟨closure_Ioo hab.ne, (example_4_10_3 a b).closure_eq,
    example_4_10_4.closure_eq, Chapter01.theorem_1_15.closure_eq⟩

abbrev FourRealClosureExamples := @p250_l18

theorem definition_4_12 (E : Set ℝ) : IsOpen E ↔ E ⊆ interior E := by
  exact subset_interior_iff_isOpen.symm

abbrev OpenByInteriorPoints := definition_4_12

theorem p251_l06 {E : Set ℝ} (hE : IsOpen E) :
    (∀ x ∈ E, ∃ δ : ℝ, 0 < δ ∧ ∀ y ∉ E, δ ≤ dist y x) ∧ E ∩ frontier E = ∅ := by
  exact ⟨fun _ hx => (p242_l11 ((definition_4_12 E).mp hE hx)).2,
    hE.inter_frontier_eq⟩

abbrev OpenSetSeparationAndBoundaryExclusion := @p251_l06

theorem example_4_13_1 : IsOpen (∅ : Set ℝ) := by
  exact isOpen_empty

abbrev EmptyRealSetOpen := example_4_13_1

theorem example_4_13_2 (a b : ℝ) : IsOpen (Ioo a b) := by
  exact isOpen_Ioo

abbrev OpenRealIntervalIsOpen := example_4_13_2

theorem example_4_13_3 (hab : a < b) : ¬ IsOpen (Icc a b) := by
  intro ho
  have h := (definition_4_12 _).mp ho (left_mem_Icc.mpr hab.le)
  rw [example_4_2_2] at h
  exact lt_irrefl _ h.1

abbrev NondegenerateClosedIntervalNotOpen := @example_4_13_3

theorem example_4_13_4 : ¬ IsOpen CountingPoints := by
  intro ho
  have h := ho.interior_eq.symm.trans example_4_2_3
  exact (range_nonempty (fun n : ℕ => (n : ℝ) + 1)).ne_empty h

abbrev CountingPointsNotOpen := example_4_13_4

theorem example_4_13_5 :
    IsOpen (Set.univ : Set ℝ) ∧ ∀ E : Set ℝ, IsClopen E ↔ E = ∅ ∨ E = univ := by
  exact ⟨isOpen_univ, fun _ => isClopen_iff⟩

abbrev RealLineOpenAndClopenClassification := example_4_13_5

theorem example_4_13_6 : ¬ IsOpen RationalPoints := by
  intro ho
  exact Chapter01.theorem_1_15.nonempty.ne_empty (ho.interior_eq.symm.trans example_4_2_5.1)

abbrev RationalPointsNotOpen := example_4_13_6

theorem p250_l25 : IsClopen (∅ : Set ℝ) ∧ ¬ IsOpen RationalPoints ∧
    ¬ IsClosed RationalPoints := by
  exact ⟨⟨example_4_10_1, example_4_13_1⟩, example_4_13_6, example_4_10_6⟩

abbrev BothOrNeitherOpenAndClosed := p250_l25

abbrev definition_4_14 (E : Set ℝ) := interior E

abbrev RealSetInterior := definition_4_14

theorem p252_l07 (a b : ℝ) :
    interior (Ioo a b) = Ioo a b ∧ interior (Icc a b) = Ioo a b ∧
    interior CountingPoints = ∅ ∧ interior RationalPoints = ∅ := by
  exact ⟨example_4_2_1 a b, example_4_2_2 a b, example_4_2_3, example_4_2_5.1⟩

abbrev FourRealInteriorExamples := p252_l07

end Bruckner.ElementaryRealAnalysis.Chapter04
