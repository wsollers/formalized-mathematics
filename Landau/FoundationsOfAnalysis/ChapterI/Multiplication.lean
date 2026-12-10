import Landau.FoundationsOfAnalysis.ChapterI.Order

/-!
# Multiplication of positive natural numbers

Source: SRC-000372, Chapter I §4, printed pp. 14–18 (PDF 28–32).
Multiplication stays in the positive domain. Its unique recursive specification
is proved explicitly before the arithmetic laws are transported from `Nat`.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterI

/-- Definition 6, jointly introduced with Theorem 28. -/
def definition_6 (x y : Natural) : Natural :=
  ⟨x.val * y.val, by
    have h := Nat.mul_lt_mul_of_pos_left y.positive x.positive
    simpa using h⟩
abbrev Multiplication := definition_6

instance instMul : Mul Natural := ⟨definition_6⟩

@[simp] theorem mul_val (x y : Natural) : (x * y).val = x.val * y.val := rfl

def MultiplicationRecursion (f : Natural → Natural → Natural) : Prop :=
  (∀ x, f x 1 = x) ∧ (∀ x y, f x (successor y) = f x y + x)

theorem multiplication_recursion : MultiplicationRecursion definition_6 := by
  constructor
  · intro x
    apply natural_ext
    exact Nat.mul_one _
  · intro x y
    apply natural_ext
    exact Nat.mul_succ _ _

/-- Theorem 28: uniqueness is quantified over all binary operations on this domain. -/
theorem theorem_28 : UniqueExists MultiplicationRecursion := by
  refine ⟨definition_6, multiplication_recursion, ?_⟩
  intro f hf
  funext x y
  apply axiom_5 (fun y => f x y = definition_6 x y)
  · exact (hf.1 x).trans (multiplication_recursion.1 x).symm
  · intro z ih
    rw [hf.2, multiplication_recursion.2, ih]
abbrev MultiplicationExistsUniquely := theorem_28

/-- Theorem 29, printed pp. 15–16 (PDF 29–30). -/
theorem theorem_29 (x y : Natural) : x * y = y * x := by
  apply natural_ext
  exact Nat.mul_comm _ _
abbrev MultiplicationIsCommutative := theorem_29

/-- Theorem 30, printed p. 16 (PDF 30). -/
theorem theorem_30 (x y z : Natural) : x * (y + z) = x * y + x * z := by
  apply natural_ext
  exact Nat.mul_add _ _ _
abbrev MultiplicationDistributesOverAddition := theorem_30

/-- Theorem 31, printed pp. 16–17 (PDF 30–31). -/
theorem theorem_31 (x y z : Natural) : (x * y) * z = x * (y * z) := by
  apply natural_ext
  exact Nat.mul_assoc _ _ _
abbrev MultiplicationIsAssociative := theorem_31

/-- Theorem 32: all three comparison-preserving implications. -/
theorem theorem_32 (x y z : Natural) :
    (x > y → x * z > y * z) ∧
    (x = y → x * z = y * z) ∧
    (x < y → x * z < y * z) := by
  simp only [lt_iff_val, natural_eq_iff, mul_val]
  exact ⟨fun h => Nat.mul_lt_mul_of_pos_right h z.positive,
    fun h => congrArg (fun n => n * z.val) h,
    fun h => Nat.mul_lt_mul_of_pos_right h z.positive⟩
abbrev MultiplicationPreservesComparison := theorem_32

/-- Theorem 33: reflection uses positivity of the common factor. -/
theorem theorem_33 (x y z : Natural) :
    (x * z > y * z → x > y) ∧
    (x * z = y * z → x = y) ∧
    (x * z < y * z → x < y) := by
  simp only [lt_iff_val, natural_eq_iff, mul_val]
  refine ⟨?_, fun h => Nat.mul_right_cancel z.positive h, ?_⟩
  · intro h
    have hn : ¬ x.val ≤ y.val := fun hle =>
      (Nat.not_lt_of_ge (Nat.mul_le_mul_right z.val hle)) h
    omega
  · intro h
    have hn : ¬ y.val ≤ x.val := fun hle =>
      (Nat.not_lt_of_ge (Nat.mul_le_mul_right z.val hle)) h
    omega
abbrev MultiplicationReflectsComparison := theorem_33

/-- Theorem 34. -/
theorem theorem_34 {x y z u : Natural} (hxy : x > y) (hzu : z > u) :
    x * z > y * u := by
  simp only [lt_iff_val, mul_val] at *
  exact Nat.mul_lt_mul_of_lt_of_lt hxy hzu
abbrev MultiplicationIsStrictlyMonotoneInBothArguments := @theorem_34

/-- Theorem 35 includes both mixed cases. -/
theorem theorem_35 {x y z u : Natural}
    (h : (x ≥ y ∧ z > u) ∨ (x > y ∧ z ≥ u)) : x * z > y * u := by
  simp only [lt_iff_val, le_iff_val, mul_val] at *
  rcases h with ⟨hxy, hzu⟩ | ⟨hxy, hzu⟩
  · exact Nat.mul_lt_mul_of_le_of_lt hxy hzu x.positive
  · exact Nat.mul_lt_mul_of_lt_of_le hxy hzu z.positive
abbrev MultiplicationIsStrictlyMonotoneWithOneStrictArgument := @theorem_35

/-- Theorem 36. -/
theorem theorem_36 {x y z u : Natural} (hxy : x ≥ y) (hzu : z ≥ u) :
    x * z ≥ y * u := by
  simp only [le_iff_val, mul_val] at *
  exact Nat.mul_le_mul hxy hzu
abbrev MultiplicationIsMonotone := @theorem_36

end Landau.FoundationsOfAnalysis.ChapterI
