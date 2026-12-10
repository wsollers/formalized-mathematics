import Landau.FoundationsOfAnalysis.ChapterI.Addition

/-!
# Ordering positive natural numbers

Source: SRC-000372, Chapter I §3, printed pp. 9–13 (PDF 23–27).
Strict order is defined by a positive additive difference, as in the book.
The value-order equivalences below justify using Lean's natural arithmetic to
prove facts about this order; they do not replace the source definitions.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterI

/-- Definition 2, printed p. 9 (PDF 23). -/
def definition_2 (x y : Natural) : Prop := ∃ u : Natural, x = y + u
abbrev GreaterThan := definition_2

/-- Definition 3, printed p. 9 (PDF 23). -/
def definition_3 (x y : Natural) : Prop := ∃ v : Natural, y = x + v
abbrev LessThan := definition_3

instance instLT : LT Natural := ⟨definition_3⟩

theorem lt_iff_val (x y : Natural) : x < y ↔ x.val < y.val := by
  constructor
  · rintro ⟨v, hv⟩
    have hp := v.positive
    have he := congrArg Natural.val hv
    simp only [add_val] at he
    omega
  · intro h
    obtain ⟨v, hv, _⟩ := (unique_difference_iff y x).mpr h
    exact ⟨v, hv⟩

/-- Theorem 10: exhaustive and mutually exclusive order cases. -/
theorem theorem_10 (x y : Natural) : ExactlyOneOfThree (x = y) (x > y) (x < y) := by
  simp only [ExactlyOneOfThree, natural_eq_iff, lt_iff_val]
  omega
abbrev OrderTrichotomy := theorem_10

/-- Theorem 11. -/
theorem theorem_11 {x y : Natural} (h : x > y) : y < x := h
abbrev GreaterThanReversesToLessThan := @theorem_11

/-- Theorem 12. -/
theorem theorem_12 {x y : Natural} (h : x < y) : y > x := h
abbrev LessThanReversesToGreaterThan := @theorem_12

/-- Definition 4, printed p. 9 (PDF 23). -/
def definition_4 (x y : Natural) : Prop := definition_2 x y ∨ x = y
abbrev GreaterOrEqual := definition_4

/-- Definition 5, printed pp. 9–10 (PDF 23–24). -/
def definition_5 (x y : Natural) : Prop := definition_3 x y ∨ x = y
abbrev LessOrEqual := definition_5

instance instLE : LE Natural := ⟨definition_5⟩

theorem le_iff_val (x y : Natural) : x ≤ y ↔ x.val ≤ y.val := by
  change (x < y ∨ x = y) ↔ _
  rw [lt_iff_val, natural_eq_iff]
  omega

/-- Lean reverses the operands of `≤` for `≥`; equality symmetry reconciles Definition 4. -/
theorem ge_iff_definition_4 (x y : Natural) : x ≥ y ↔ definition_4 x y := by
  change (y < x ∨ y = x) ↔ (y < x ∨ x = y)
  simp only [eq_comm]

/-- Theorem 13. -/
theorem theorem_13 {x y : Natural} (h : x ≥ y) : y ≤ x := h
abbrev GreaterOrEqualReversesToLessOrEqual := @theorem_13

/-- Theorem 14. -/
theorem theorem_14 {x y : Natural} (h : x ≤ y) : y ≥ x := h
abbrev LessOrEqualReversesToGreaterOrEqual := @theorem_14

/-- Theorem 15, printed p. 10 (PDF 24). -/
theorem theorem_15 {x y z : Natural} (hxy : x < y) (hyz : y < z) : x < z := by
  simp only [lt_iff_val] at *
  omega
abbrev StrictOrderIsTransitive := @theorem_15

/-- Theorem 16 includes both mixed strict/non-strict cases. -/
theorem theorem_16 {x y z : Natural}
    (h : (x ≤ y ∧ y < z) ∨ (x < y ∧ y ≤ z)) : x < z := by
  simp only [le_iff_val, lt_iff_val] at *
  omega
abbrev MixedOrderIsTransitive := @theorem_16

/-- Theorem 17, printed pp. 10–11 (PDF 24–25). -/
theorem theorem_17 {x y z : Natural} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  simp only [le_iff_val] at *
  omega
abbrev NonStrictOrderIsTransitive := @theorem_17

/-- Theorem 18. -/
theorem theorem_18 (x y : Natural) : x + y > x := ⟨y, rfl⟩
abbrev SumExceedsLeftOperand := theorem_18

/-- Theorem 19. The three implications preserve the word "respectively". -/
theorem theorem_19 (x y z : Natural) :
    (x > y → x + z > y + z) ∧
    (x = y → x + z = y + z) ∧
    (x < y → x + z < y + z) := by
  simp only [lt_iff_val, natural_eq_iff, add_val]
  omega
abbrev AdditionPreservesComparison := theorem_19

/-- Theorem 20. Each comparison can be recovered from the corresponding sums. -/
theorem theorem_20 (x y z : Natural) :
    (x + z > y + z → x > y) ∧
    (x + z = y + z → x = y) ∧
    (x + z < y + z → x < y) := by
  simp only [lt_iff_val, natural_eq_iff, add_val]
  omega
abbrev AdditionReflectsComparison := theorem_20

/-- Theorem 21. -/
theorem theorem_21 {x y z u : Natural} (hxy : x > y) (hzu : z > u) :
    x + z > y + u := by
  simp only [lt_iff_val, add_val] at *
  omega
abbrev AdditionIsStrictlyMonotoneInBothArguments := @theorem_21

/-- Theorem 22 includes both positions of the strict inequality. -/
theorem theorem_22 {x y z u : Natural}
    (h : (x ≥ y ∧ z > u) ∨ (x > y ∧ z ≥ u)) : x + z > y + u := by
  simp only [lt_iff_val, le_iff_val, add_val] at *
  omega
abbrev AdditionIsStrictlyMonotoneWithOneStrictArgument := @theorem_22

/-- Theorem 23. -/
theorem theorem_23 {x y z u : Natural} (hxy : x ≥ y) (hzu : z ≥ u) :
    x + z ≥ y + u := by
  simp only [le_iff_val, add_val] at *
  omega
abbrev AdditionIsMonotone := @theorem_23

/-- Theorem 24. -/
theorem theorem_24 (x : Natural) : x ≥ 1 := by
  have := x.positive
  change (1 : Natural) ≤ x
  rw [le_iff_val, one_val]
  omega
abbrev OneIsLeast := theorem_24

/-- Theorem 25. -/
theorem theorem_25 {x y : Natural} (h : y > x) : y ≥ x + 1 := by
  simp only [lt_iff_val, le_iff_val, add_val, one_val] at *
  omega
abbrev StrictlyGreaterIsAtLeastSuccessor := @theorem_25

/-- Theorem 26. -/
theorem theorem_26 {x y : Natural} (h : y < x + 1) : y ≤ x := by
  simp only [lt_iff_val, le_iff_val, add_val, one_val] at *
  omega
abbrev BelowSuccessorIsAtMost := @theorem_26

/-- Theorem 27, printed p. 13 (PDF 27).

A set is represented by its membership predicate. No decidability or finiteness
assumption is imposed. The least element belongs to the set and is *strictly*
smaller than every different member, matching the parenthetical definition.
-/
theorem theorem_27 (P : Natural → Prop) (nonempty : ∃ x, P x) :
    ∃ m, P m ∧ ∀ x, P x → x ≠ m → m < x := by
  classical
  have find_least : ∀ n : Nat, ∀ x : Natural, x.val = n → P x →
      ∃ m, P m ∧ ∀ y, P y → y ≠ m → m < y := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x hx hPx
      by_cases smaller : ∃ y, P y ∧ y.val < x.val
      · obtain ⟨y, hPy, hy⟩ := smaller
        exact ih y.val (by omega) y rfl hPy
      · refine ⟨x, hPx, ?_⟩
        intro y hPy hne
        apply (lt_iff_val x y).mpr
        have not_smaller : ¬ y.val < x.val := fun h => smaller ⟨y, hPy, h⟩
        have unequal : y.val ≠ x.val := fun h => hne (natural_ext h)
        omega
  obtain ⟨x, hx⟩ := nonempty
  exact find_least x.val x rfl hx
abbrev NonemptySetHasLeastElement := theorem_27

end Landau.FoundationsOfAnalysis.ChapterI
