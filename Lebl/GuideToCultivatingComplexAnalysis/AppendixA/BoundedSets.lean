import Lebl.GuideToCultivatingComplexAnalysis.AppendixA.MetricAxioms

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.AppendixA
open Set

/-- Definition A.1.10 requires a center in the ambient space, even
for the empty subset. The bound can be any real number. -/
def definition_A_1_10 {X : Type*} [MetricSpace X] (S : Set X) : Prop :=
  ∃ p : X, ∃ B : ℝ, ∀ x ∈ S, dist p x ≤ B
abbrev BoundedAboutSomePoint := @definition_A_1_10 -- 235:9-13

open Classical in
/-- The discrete distance on an arbitrary set, p. 235. -/
def p235_l15 {X : Type*} (x y : X) : ℝ := if x = y then 0 else 1
abbrev UnitOffDiagonal := @p235_l15 -- 235:15-16

/-- The ordinary real line has points farther from a proposed center
than any proposed bound. In the discrete metric, zero serves as a
center and one is a bound. -/
theorem p235_l14 : ¬BoundedAboutSomePoint (univ : Set ℝ) ∧
    ∃ c : ℝ, ∀ x : ℝ, UnitOffDiagonal c x ≤ 1 := by
  constructor
  · rintro ⟨center, B, bound⟩
    have far := bound (center - (B + 1)) (mem_univ _)
    rw [Real.dist_eq, sub_sub_cancel] at far
    exact (lt_add_one B).not_ge ((le_abs_self _).trans far)
  · refine ⟨0, fun x => ?_⟩
    unfold UnitOffDiagonal p235_l15
    split
    · exact zero_le_one
    · exact le_rfl
abbrev TwoMetricsOnTheLine := @p235_l14 -- 235:14-16

/-- Supplied solution of Exercise A.1.1. When x and y are distinct,
the first leg already has length one, which bounds every distance.
No point has to be chosen from X. -/
theorem exercise_A_1_1 (X : Type*) : MetricConditions (UnitOffDiagonal (X := X)) := by
  have nonnegative (x y : X) : 0 ≤ UnitOffDiagonal x y := by
    unfold UnitOffDiagonal p235_l15
    split
    · exact le_rfl
    · exact zero_le_one
  refine ⟨nonnegative, ?_, ?_, ?_⟩
  · intro x y
    simp [UnitOffDiagonal, p235_l15]
  · intro x y
    by_cases same : x = y
    · subst y
      rfl
    simp [UnitOffDiagonal, p235_l15, same, Ne.symm same]
  · intro x y z
    by_cases same : x = y
    · subst y
      simp [UnitOffDiagonal, p235_l15]
    have first : UnitOffDiagonal x y = 1 := if_neg same
    have direct : UnitOffDiagonal x z ≤ 1 := by
      unfold UnitOffDiagonal p235_l15
      split
      · exact zero_le_one
      · exact le_rfl
    rw [first]
    exact direct.trans (le_add_of_nonneg_right (nonnegative y z))
abbrev UnitOffDiagonalIsMetric := @exercise_A_1_1 -- 235:23-24

/-- Counterexample to the assertion on p. 235, lines 16–17.
Exercise A.1.1 permits the discrete metric on the empty set, but
Definition A.1.10 would require a point of this set as a center. -/
theorem p235_l16_counterexample :
    ¬∃ center : Empty, ∃ bound : ℝ, ∀ x : Empty, UnitOffDiagonal center x ≤ bound := by
  rintro ⟨center, _⟩
  exact Empty.elim center
abbrev EmptySpaceHasNoCenter := @p235_l16_counterexample -- 235:16-17

/-- Correction of p. 235, lines 16–17. With a point available as
center, the entire discrete space lies at distance at most one. -/
theorem p235_l16_corrected {X : Type*} [MetricSpace X] [Nonempty X]
    (discrete : ∀ x y : X, x ≠ y → dist x y = 1) :
    BoundedAboutSomePoint (univ : Set X) := by
  obtain ⟨center⟩ := ‹Nonempty X›
  refine ⟨center, 1, ?_⟩
  intro x _
  by_cases same : center = x
  · rw [same, dist_self]
    exact zero_le_one
  · exact (discrete center x same).le
abbrev NonemptyDiscreteBound := @p235_l16_corrected -- 235:16-17

end Lebl.GuideToCultivatingComplexAnalysis.AppendixA
