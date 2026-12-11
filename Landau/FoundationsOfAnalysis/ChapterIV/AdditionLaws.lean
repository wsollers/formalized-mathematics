import Landau.FoundationsOfAnalysis.ChapterIV.Addition

/-!
# Addition of positive differences and associativity

Source: SRC-000372, Chapter IV §3, printed pp. 79–83 (PDF 93–97).
The balance predicate below records the positive-cut equation represented by a
signed number. It is a proof device, not a replacement number system or axiom.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterIV

open ChapterIII (Cut)
local infixl:65 " +𝚌 " => ChapterIII.definition_34

theorem cut_add_left_comm (a b c : Cut) : a +𝚌 (b +𝚌 c) = b +𝚌 (a +𝚌 c) := by
  rw [← ChapterIII.theorem_131, ChapterIII.theorem_130 a b, ChapterIII.theorem_131]

/-- A signed difference represented by two positive cuts, without zero cuts. -/
def realDifferenceBalance : RealNumber → Cut → Cut → Prop
  | .positive ξ, a, b => a = b +𝚌 ξ
  | .zero, a, b => a = b
  | .negative ξ, a, b => b = a +𝚌 ξ

theorem signedCutDifference_balance (a b : Cut) :
    realDifferenceBalance (signedCutDifference a b) a b := by
  classical
  by_cases h : ChapterIII.definition_30 a b
  · simp only [signedCutDifference, dif_pos h, realDifferenceBalance]
    exact (ChapterIII.cut_subtraction_spec a b h).1.symm
  · by_cases hr : ChapterIII.definition_30 b a
    · simp only [signedCutDifference, dif_neg h, dif_pos hr, realDifferenceBalance]
      exact (ChapterIII.cut_subtraction_spec b a hr).1.symm
    · simp only [signedCutDifference, dif_neg h, dif_neg hr, realDifferenceBalance]
      rcases (ChapterIII.theorem_123 a b).1 with he | hg | hl
      · exact he
      · exact False.elim (h hg)
      · exact False.elim (hr (ChapterIII.theorem_122 hl))

theorem realDifferenceBalance_unique {Ξ : RealNumber} {a b : Cut}
    (h : realDifferenceBalance Ξ a b) : Ξ = signedCutDifference a b := by
  cases Ξ with
  | positive ξ =>
    change a = b +𝚌 ξ at h
    rw [h, ChapterIII.theorem_130 b ξ, signedCutDifference_add_cancel]
  | zero =>
    change a = b at h
    rw [h, signedCutDifference_self]
  | negative ξ =>
    change b = a +𝚌 ξ at h
    rw [h, ChapterIII.theorem_130 a ξ, ← signedCutDifference_swap, signedCutDifference_add_cancel]
    rfl

theorem realDifferenceBalance_mixed (ξ η a b c d : Cut)
    (hξ : a = b +𝚌 ξ) (hη : d = c +𝚌 η) :
    realDifferenceBalance (signedCutDifference ξ η) (a +𝚌 c) (b +𝚌 d) := by
  classical
  by_cases hg : ChapterIII.definition_30 ξ η
  · simp only [signedCutDifference, dif_pos hg, realDifferenceBalance]
    have hd := (ChapterIII.cut_subtraction_spec ξ η hg).1
    rw [hξ, hη]
    rw (occs := .pos [1]) [← hd]
    simp only [ChapterIII.theorem_131, ChapterIII.theorem_130, cut_add_left_comm]
  · by_cases hr : ChapterIII.definition_30 η ξ
    · simp only [signedCutDifference, dif_neg hg, dif_pos hr, realDifferenceBalance]
      have hd := (ChapterIII.cut_subtraction_spec η ξ hr).1
      rw [hξ, hη]
      rw (occs := .pos [1]) [← hd]
      simp only [ChapterIII.theorem_131, ChapterIII.theorem_130, cut_add_left_comm]
    · have he : ξ = η := by
        rcases (ChapterIII.theorem_123 ξ η).1 with h | h | h
        · exact h
        · exact False.elim (hg h)
        · exact False.elim (hr (ChapterIII.theorem_122 h))
      simp only [signedCutDifference, dif_neg hg, dif_neg hr, realDifferenceBalance]
      rw [hξ, hη, he]
      simp only [ChapterIII.theorem_130, cut_add_left_comm]

theorem realDifferenceBalance_add {Ξ Η : RealNumber} {a b c d : Cut}
    (hΞ : realDifferenceBalance Ξ a b) (hΗ : realDifferenceBalance Η c d) :
    realDifferenceBalance (definition_52 Ξ Η) (a +𝚌 c) (b +𝚌 d) := by
  cases Ξ <;> cases Η <;> simp only [realDifferenceBalance, definition_52] at *
  case positive.negative ξ η => exact realDifferenceBalance_mixed ξ η a b c d hΞ hΗ
  case negative.positive ξ η =>
    have h := realDifferenceBalance_mixed η ξ c d a b hΗ hΞ
    simpa only [realDifferenceBalance, ChapterIII.theorem_130] using h
  all_goals simp only [hΞ, hΗ, ChapterIII.theorem_130, cut_add_left_comm]

/-- Theorem 185 retains arbitrary positive-difference representations of both inputs. -/
theorem theorem_185 (Ξ Η : RealNumber) (ξ₁ ξ₂ η₁ η₂ : Cut)
    (hΞ : Ξ = definition_54 (.positive ξ₁) (.positive ξ₂))
    (hΗ : Η = definition_54 (.positive η₁) (.positive η₂)) :
    definition_52 Ξ Η = definition_54 (.positive (ξ₁ +𝚌 η₁)) (.positive (ξ₂ +𝚌 η₂)) := by
  apply realDifferenceBalance_unique
  apply realDifferenceBalance_add
  · rw [hΞ]
    exact signedCutDifference_balance ξ₁ ξ₂
  · rw [hΗ]
    exact signedCutDifference_balance η₁ η₂
abbrev RealAdditionCombinesPositiveDifferences := theorem_185

theorem theorem_186 (Ξ Η Ζ : RealNumber) :
    definition_52 (definition_52 Ξ Η) Ζ = definition_52 Ξ (definition_52 Η Ζ) := by
  rcases theorem_184 Ξ with ⟨a, b, hΞ⟩
  rcases theorem_184 Η with ⟨c, d, hΗ⟩
  rcases theorem_184 Ζ with ⟨e, f, hΖ⟩
  have hΞΗ := theorem_185 Ξ Η a b c d hΞ hΗ
  have hΗΖ := theorem_185 Η Ζ c d e f hΗ hΖ
  rw [theorem_185 _ Ζ _ _ e f hΞΗ hΖ,
    theorem_185 Ξ _ a b _ _ hΞ hΗΖ, ChapterIII.theorem_131, ChapterIII.theorem_131]
abbrev RealAdditionIsAssociative := theorem_186

theorem real_add_zero (Ξ : RealNumber) : definition_52 Ξ .zero = Ξ := by
  cases Ξ <;> rfl

/-- Theorem 187 identifies the unique solution explicitly as the difference. -/
theorem theorem_187 (Ξ Η : RealNumber) :
    definition_52 Η (definition_54 Ξ Η) = Ξ ∧
    ∀ Υ, definition_52 Η Υ = Ξ → Υ = definition_54 Ξ Η := by
  constructor
  · rw [theorem_175 Η, definition_54, theorem_186,
      theorem_175 (definition_53 Η) Η, theorem_179, real_add_zero]
  · intro Υ hΥ
    calc
      Υ = definition_52 .zero Υ := rfl
      _ = definition_52 (definition_52 (definition_53 Η) Η) Υ := by
        rw [theorem_175 (definition_53 Η) Η, theorem_179]
      _ = definition_52 (definition_53 Η) (definition_52 Η Υ) := theorem_186 _ _ _
      _ = definition_52 (definition_53 Η) Ξ := by rw [hΥ]
      _ = definition_54 Ξ Η := theorem_175 _ _
abbrev RealDifferenceIsUniqueAdditionSolution := theorem_187

theorem real_add_left_comm (Ξ Η Ζ : RealNumber) :
    definition_52 Ξ (definition_52 Η Ζ) = definition_52 Η (definition_52 Ξ Ζ) := by
  rw [← theorem_186, theorem_175 Ξ Η, theorem_186]

theorem realDifference_add_cancel (Ξ Η Ζ : RealNumber) :
    definition_54 (definition_52 Ξ Ζ) (definition_52 Η Ζ) = definition_54 Ξ Η := by
  simp only [definition_54, theorem_180]
  calc
    definition_52 (definition_52 Ξ Ζ) (definition_52 (definition_53 Η) (definition_53 Ζ)) =
        definition_52 (definition_52 Ξ (definition_53 Η)) (definition_52 Ζ (definition_53 Ζ)) := by
      simp only [theorem_186, real_add_left_comm]
    _ = definition_52 Ξ (definition_53 Η) := by rw [theorem_179, real_add_zero]

theorem theorem_188 (Ξ Η Ζ : RealNumber) :
    (definition_45 Ξ Η → definition_45 (definition_52 Ξ Ζ) (definition_52 Η Ζ)) ∧
    (Ξ = Η → definition_52 Ξ Ζ = definition_52 Η Ζ) ∧
    (definition_46 Ξ Η → definition_46 (definition_52 Ξ Ζ) (definition_52 Η Ζ)) := by
  have h := theorem_182 (definition_52 Ξ Ζ) (definition_52 Η Ζ)
  rw [realDifference_add_cancel] at h
  exact ⟨fun hg => h.1.mp ((theorem_182 Ξ Η).1.mpr hg),
    fun he => congrArg (fun X => definition_52 X Ζ) he,
    fun hl => h.2.2.mp ((theorem_182 Ξ Η).2.2.mpr hl)⟩
abbrev RealAdditionPreservesComparison := theorem_188

theorem theorem_189 {Ξ Η Ζ Υ : RealNumber}
    (hΞΗ : definition_45 Ξ Η) (hΖΥ : definition_45 Ζ Υ) :
    definition_45 (definition_52 Ξ Ζ) (definition_52 Η Υ) := by
  have h₁ := (theorem_188 Ξ Η Ζ).1 hΞΗ
  have h₂ := (theorem_188 Ζ Υ Η).1 hΖΥ
  rw [theorem_175 Ζ Η, theorem_175 Υ Η] at h₂
  exact theorem_171 h₂ h₁
abbrev RealAdditionPreservesTwoStrictComparisons := @theorem_189

theorem theorem_190 {Ξ Η Ζ Υ : RealNumber}
    (h : (definition_47 Ξ Η ∧ definition_45 Ζ Υ) ∨
      (definition_45 Ξ Η ∧ definition_47 Ζ Υ)) :
    definition_45 (definition_52 Ξ Ζ) (definition_52 Η Υ) := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rcases h₁ with h₁ | h₁
    · exact theorem_189 h₁ h₂
    · subst Η
      rw [theorem_175 Ξ Ζ, theorem_175 Ξ Υ]
      exact (theorem_188 Ζ Υ Ξ).1 h₂
  · rcases h₂ with h₂ | h₂
    · exact theorem_189 h₁ h₂
    · subst Υ
      exact (theorem_188 Ξ Η Ζ).1 h₁
abbrev RealAdditionPreservesMixedComparisons := @theorem_190

theorem theorem_191 {Ξ Η Ζ Υ : RealNumber}
    (h₁ : definition_47 Ξ Η) (h₂ : definition_47 Ζ Υ) :
    definition_47 (definition_52 Ξ Ζ) (definition_52 Η Υ) := by
  rcases h₁ with h₁ | h₁
  · exact Or.inl (theorem_190 (Or.inr ⟨h₁, h₂⟩))
  · rcases h₂ with h₂ | h₂
    · exact Or.inl (theorem_190 (Or.inl ⟨Or.inr h₁, h₂⟩))
    · exact Or.inr (h₁ ▸ h₂ ▸ rfl)
abbrev RealAdditionPreservesNonStrictComparisons := @theorem_191

end Landau.FoundationsOfAnalysis.ChapterIV
