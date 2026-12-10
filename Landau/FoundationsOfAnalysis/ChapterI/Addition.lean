import Landau.FoundationsOfAnalysis.ChapterI.Basic

/-!
# Addition of positive natural numbers

Source: SRC-000372, Chapter I §2, printed pp. 3–8 (PDF 17–22).
The chosen implementation is positive `Nat` addition. Theorem 4 proves that it
is the unique operation satisfying Landau's two recursion equations.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterI

/-- Definition 1, printed p. 4 (PDF 18), joint with Theorem 4. -/
def definition_1 (x y : Natural) : Natural :=
  ⟨x.val + y.val, by have := x.positive; omega⟩
abbrev Addition := definition_1

instance instAdd : Add Natural := ⟨definition_1⟩

@[simp] theorem add_val (x y : Natural) : (x + y).val = x.val + y.val := rfl

/-- The specification whose unique solution is Landau's addition. -/
def AdditionRecursion (f : Natural → Natural → Natural) : Prop :=
  (∀ x, f x 1 = successor x) ∧ (∀ x y, f x (successor y) = successor (f x y))

theorem addition_recursion : AdditionRecursion definition_1 := by
  constructor
  · intro x; rfl
  · intro x y
    apply natural_ext
    change x.val + (y.val + 1) = (x.val + y.val) + 1
    omega

/-- Theorem 4: existence and uniqueness of the *binary operation*. -/
theorem theorem_4 : UniqueExists AdditionRecursion := by
  refine ⟨definition_1, addition_recursion, ?_⟩
  intro f hf
  funext x y
  apply axiom_5 (fun y => f x y = definition_1 x y)
  · exact (hf.1 x).trans (addition_recursion.1 x).symm
  · intro z ih
    rw [hf.2, addition_recursion.2, ih]
abbrev AdditionExistsUniquely := theorem_4

/-- Theorem 5, printed p. 5 (PDF 19). -/
theorem theorem_5 (x y z : Natural) : (x + y) + z = x + (y + z) := by
  apply natural_ext
  exact Nat.add_assoc _ _ _
abbrev AdditionIsAssociative := theorem_5

/-- Theorem 6, printed p. 6 (PDF 20). -/
theorem theorem_6 (x y : Natural) : x + y = y + x := by
  apply natural_ext
  exact Nat.add_comm _ _
abbrev AdditionIsCommutative := theorem_6

/-- Theorem 7, printed p. 6 (PDF 20). Positivity is essential. -/
theorem theorem_7 (x y : Natural) : y ≠ x + y := by
  have := x.positive
  simp only [ne_eq, natural_eq_iff, add_val]
  omega
abbrev AddingPositiveNumberChangesRightOperand := theorem_7

/-- Theorem 8, printed pp. 6–7 (PDF 20–21). -/
theorem theorem_8 (x : Natural) {y z : Natural} (h : y ≠ z) : x + y ≠ x + z := by
  simp only [ne_eq, natural_eq_iff, add_val] at *
  omega
abbrev AdditionPreservesRightInequality := @theorem_8

/-- A positive additive difference exists uniquely precisely when values increase. -/
theorem unique_difference_iff (x y : Natural) :
    UniqueExists (fun u => x = y + u) ↔ y.val < x.val := by
  constructor
  · rintro ⟨u, hu, _⟩
    have := u.positive
    have := congrArg Natural.val hu
    simp only [add_val] at this
    omega
  · intro h
    let u : Natural := ⟨x.val - y.val, by omega⟩
    refine ⟨u, natural_ext (by change x.val = y.val + (x.val - y.val); omega), ?_⟩
    intro v hv
    apply natural_ext
    have := congrArg Natural.val hv
    simp only [add_val] at this
    change v.val = x.val - y.val
    omega

/-- Theorem 9, printed pp. 7–8 (PDF 21–22).

Both uniqueness of the positive differences and exclusivity of the three cases
are included; an ordinary nonexclusive disjunction would omit source content.
-/
theorem theorem_9 (x y : Natural) :
    ExactlyOneOfThree (x = y)
      (UniqueExists (fun u => x = y + u))
      (UniqueExists (fun v => y = x + v)) := by
  simp only [ExactlyOneOfThree, unique_difference_iff]
  simp only [natural_eq_iff]
  omega
abbrev AdditiveTrichotomy := theorem_9

end Landau.FoundationsOfAnalysis.ChapterI
