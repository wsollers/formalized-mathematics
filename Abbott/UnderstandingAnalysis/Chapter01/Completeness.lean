import Abbott.UnderstandingAnalysis.Chapter01.Exercises12C
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-! The opening of section 1.3: real arithmetic, completeness and bounds. -/
namespace Abbott.UnderstandingAnalysis.Chapter01

theorem exercise_1_2_13_c {α : Type*} (A : ℕ+ → Set α) :
    (⋃ i, A i)ᶜ = ⋂ i, (A i)ᶜ := Set.compl_iUnion A
abbrev InfiniteDeMorganLaw := @exercise_1_2_13_c

theorem theorem_P027L042 : Function.Injective (fun q : ℚ => (q : ℝ)) :=
  Rat.cast_injective
abbrev RationalEmbeddingInReals := theorem_P027L042

theorem theorem_P027L043 (p q : ℚ) :
    ((p + q : ℚ) : ℝ) = (p : ℝ) + q ∧
    ((p * q : ℚ) : ℝ) = (p : ℝ) * q := ⟨Rat.cast_add p q, Rat.cast_mul p q⟩
abbrev RealArithmeticExtendsRationalArithmetic := theorem_P027L043

theorem theorem_P027L044 (x : ℝ) :
    x + -x = 0 ∧ (x ≠ 0 → x * x⁻¹ = 1) := ⟨add_neg_cancel x, mul_inv_cancel₀⟩
abbrev RealAdditiveAndMultiplicativeInverses := theorem_P027L044

theorem theorem_P027L045 : IsField ℝ := Field.toIsField ℝ
abbrev RealNumbersFormAField := theorem_P027L045

theorem theorem_P027L048 (p q : ℚ) : (p : ℝ) < q ↔ p < q := Rat.cast_lt
abbrev RealOrderExtendsRationalOrder := theorem_P027L048

theorem theorem_P027L049 (a b c : ℝ) (hab : a < b) (hc : 0 < c) :
    a * c < b * c := mul_lt_mul_of_pos_right hab hc
abbrev MultiplyStrictInequalityByPositiveReal := theorem_P027L049

/-- The book's completeness axiom is a theorem of Mathlib's real numbers. -/
theorem theorem_P028L023 (A : Set ℝ) (hne : A.Nonempty) (hb : BddAbove A) :
    ∃ s : ℝ, IsLUB A s := ⟨sSup A, isLUB_csSup hne hb⟩
abbrev RealLeastUpperBoundCompleteness := theorem_P028L023

theorem definition_1_3_1_upper (A : Set ℝ) (b : ℝ) :
    b ∈ upperBounds A ↔ ∀ a ∈ A, a ≤ b := Iff.rfl
abbrev UpperBoundDefinition := definition_1_3_1_upper

theorem definition_1_3_1_above (A : Set ℝ) :
    BddAbove A ↔ ∃ b : ℝ, ∀ a ∈ A, a ≤ b := Iff.rfl
abbrev BoundedAboveDefinition := definition_1_3_1_above

theorem definition_1_3_1_lower (A : Set ℝ) (l : ℝ) :
    l ∈ lowerBounds A ↔ ∀ a ∈ A, l ≤ a := Iff.rfl
abbrev LowerBoundDefinition := definition_1_3_1_lower

theorem definition_1_3_1_below (A : Set ℝ) :
    BddBelow A ↔ ∃ l : ℝ, ∀ a ∈ A, l ≤ a := Iff.rfl
abbrev BoundedBelowDefinition := definition_1_3_1_below

theorem definition_1_3_2 (A : Set ℝ) (s : ℝ) :
    IsLUB A s ↔ (∀ a ∈ A, a ≤ s) ∧ (∀ b, (∀ a ∈ A, a ≤ b) → s ≤ b) :=
  Iff.rfl
abbrev LeastUpperBoundDefinition := definition_1_3_2

theorem definition_P028L037 (A : Set ℝ) (hne : A.Nonempty) (hb : BddAbove A)
    (s : ℝ) : IsLUB A s ↔ s = sSup A := by
  constructor
  · intro h; exact h.unique (isLUB_csSup hne hb)
  · rintro rfl; exact isLUB_csSup hne hb
abbrev SupremumNotation := definition_P028L037

theorem definition_P028L040 (A : Set ℝ) (s : ℝ) :
    IsGLB A s ↔ (∀ a ∈ A, s ≤ a) ∧ (∀ b, (∀ a ∈ A, b ≤ a) → b ≤ s) :=
  Iff.rfl
abbrev GreatestLowerBoundDefinition := definition_P028L040

theorem theorem_P028L042 (A : Set ℝ) (s₁ s₂ : ℝ)
    (h₁ : IsLUB A s₁) (h₂ : IsLUB A s₂) : s₁ = s₂ := h₁.unique h₂
abbrev LeastUpperBoundUnique := theorem_P028L042

end Abbott.UnderstandingAnalysis.Chapter01
