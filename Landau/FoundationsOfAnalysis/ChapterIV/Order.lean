import Landau.FoundationsOfAnalysis.ChapterIV.RealNumbers

/-!
# Ordering signed real numbers

Source: SRC-000372, Chapter IV §2, printed pp. 70–73 (PDF 84–87).
Positive comparisons retain cut order. Negative comparisons reverse magnitude
order, and zero lies strictly between the two signed copies.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterIV

def definition_44 : RealNumber → RealNumber
  | .positive ξ => .positive ξ
  | .zero => .zero
  | .negative ξ => .positive ξ
abbrev RealAbsoluteValue := definition_44

theorem theorem_166 {Ξ : RealNumber} (h : IsPositive Ξ ∨ IsNegative Ξ) :
    IsPositive (definition_44 Ξ) := by
  cases Ξ <;> simp_all [IsPositive, IsNegative, definition_44]
abbrev NonzeroRealAbsoluteValueIsPositive := @theorem_166

/-- Definition 45 extends the already defined comparison of positive cuts. -/
def definition_45 : RealNumber → RealNumber → Prop
  | .positive ξ, .positive η => ChapterIII.definition_30 ξ η
  | .negative ξ, .negative η => ChapterIII.definition_31 ξ η
  | .zero, .negative _ => True
  | .positive _, .negative _ => True
  | .positive _, .zero => True
  | _, _ => False
abbrev RealGreaterThan := definition_45

def definition_46 (Ξ Η : RealNumber) : Prop := definition_45 Η Ξ
abbrev RealLessThan := definition_46

theorem cut_greater_reverse_iff (ξ η : ChapterIII.Cut) :
    ChapterIII.definition_30 η ξ ↔ ChapterIII.definition_31 ξ η :=
  ⟨ChapterIII.theorem_121, ChapterIII.theorem_122⟩

theorem theorem_167 (Ξ Η : RealNumber) :
    ExactlyOneOfThree (Ξ = Η) (definition_45 Ξ Η) (definition_46 Ξ Η) := by
  cases Ξ <;> cases Η <;>
    simp only [ExactlyOneOfThree, definition_45, definition_46,
      definition_43.positive.injEq, definition_43.negative.injEq]
  case positive.positive ξ η =>
    rw [cut_greater_reverse_iff ξ η]
    exact ChapterIII.theorem_123 ξ η
  case negative.negative ξ η =>
    have h := ChapterIII.theorem_123 η ξ
    rw [← cut_greater_reverse_iff ξ η]
    simpa only [ExactlyOneOfThree, eq_comm] using h
  all_goals simp
abbrev RealOrderTrichotomy := theorem_167

def definition_47 (Ξ Η : RealNumber) : Prop := definition_45 Ξ Η ∨ Ξ = Η
abbrev RealGreaterThanOrEqual := definition_47

def definition_48 (Ξ Η : RealNumber) : Prop := definition_46 Ξ Η ∨ Ξ = Η
abbrev RealLessThanOrEqual := definition_48

theorem theorem_168 (Ξ Η : RealNumber) : definition_47 Ξ Η ↔ definition_48 Η Ξ := by
  simp only [definition_47, definition_48, definition_46, eq_comm]
abbrev RealNonStrictOrderReverses := theorem_168

theorem theorem_169 (Ξ : RealNumber) :
    (IsPositive Ξ ↔ definition_45 Ξ .zero) ∧
    (IsNegative Ξ ↔ definition_46 Ξ .zero) := by
  cases Ξ <;> simp [IsPositive, IsNegative, definition_45, definition_46]
abbrev RealSignsAreComparisonsWithZero := theorem_169

theorem theorem_170 (Ξ : RealNumber) : definition_47 (definition_44 Ξ) .zero := by
  cases Ξ <;> simp [definition_44, definition_45, definition_47]
abbrev RealAbsoluteValueIsNonnegative := theorem_170

theorem theorem_171 {Ξ Η Ζ : RealNumber}
    (h₁ : definition_46 Ξ Η) (h₂ : definition_46 Η Ζ) : definition_46 Ξ Ζ := by
  cases Ξ <;> cases Η <;> cases Ζ <;>
    simp_all only [definition_46, definition_45]
  case positive.positive.positive ξ η ζ =>
    exact ChapterIII.theorem_122 (ChapterIII.theorem_126
      (ChapterIII.theorem_121 h₁) (ChapterIII.theorem_121 h₂))
  case negative.negative.negative ξ η ζ =>
    exact ChapterIII.theorem_126 h₂ h₁
abbrev RealStrictOrderIsTransitive := @theorem_171

theorem theorem_172 {Ξ Η Ζ : RealNumber}
    (h : (definition_48 Ξ Η ∧ definition_46 Η Ζ) ∨
      (definition_46 Ξ Η ∧ definition_48 Η Ζ)) : definition_46 Ξ Ζ := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rcases h₁ with h₁ | h₁
    · exact theorem_171 h₁ h₂
    · exact h₁ ▸ h₂
  · rcases h₂ with h₂ | h₂
    · exact theorem_171 h₁ h₂
    · exact h₂ ▸ h₁
abbrev RealMixedOrderIsTransitive := @theorem_172

theorem theorem_173 {Ξ Η Ζ : RealNumber}
    (h₁ : definition_48 Ξ Η) (h₂ : definition_48 Η Ζ) : definition_48 Ξ Ζ := by
  rcases h₁ with h₁ | h₁
  · exact Or.inl (theorem_172 (Or.inr ⟨h₁, h₂⟩))
  · exact h₁ ▸ h₂
abbrev RealNonStrictOrderIsTransitive := @theorem_173

namespace Section2

/-- The compatibility note after Definition 46, printed p. 70. -/
theorem unnumbered_supporting_result_p084_l046_o01 (ξ η : ChapterIII.Cut) :
    definition_46 (.positive ξ) (.positive η) ↔ ChapterIII.definition_31 ξ η :=
  cut_greater_reverse_iff ξ η
abbrev RealLessThanExtendsCutLessThan := unnumbered_supporting_result_p084_l046_o01

end Section2

end Landau.FoundationsOfAnalysis.ChapterIV

