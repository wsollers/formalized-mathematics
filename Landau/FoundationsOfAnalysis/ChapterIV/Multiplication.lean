import Landau.FoundationsOfAnalysis.ChapterIV.AdditionLaws

/-!
# Signed real multiplication

Source: SRC-000372, Chapter IV §4, printed pp. 84–87 (PDF 98–101).
The positive product is the existing cut product. Equal signs yield a positive
product, opposite signs a negative product, and a zero factor yields zero.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterIV

open ChapterIII (Cut)
local infixl:65 " +𝚌 " => ChapterIII.definition_34
local infixl:70 " *𝚌 " => ChapterIII.definition_36

def definition_55 : RealNumber → RealNumber → RealNumber
  | .positive ξ, .positive η => .positive (ξ *𝚌 η)
  | .positive ξ, .negative η => .negative (ξ *𝚌 η)
  | .negative ξ, .positive η => .negative (ξ *𝚌 η)
  | .negative ξ, .negative η => .positive (ξ *𝚌 η)
  | _, _ => .zero
abbrev RealMultiplication := definition_55

theorem theorem_192 (Ξ Η : RealNumber) : definition_55 Ξ Η = .zero ↔ Ξ = .zero ∨ Η = .zero := by
  cases Ξ <;> cases Η <;> simp [definition_55]
abbrev RealProductIsZeroExactlyWhenFactorIsZero := theorem_192

theorem theorem_193 (Ξ Η : RealNumber) :
    definition_44 (definition_55 Ξ Η) = definition_55 (definition_44 Ξ) (definition_44 Η) := by
  cases Ξ <;> cases Η <;> rfl
abbrev RealAbsoluteValuePreservesMultiplication := theorem_193

theorem theorem_194 (Ξ Η : RealNumber) : definition_55 Ξ Η = definition_55 Η Ξ := by
  cases Ξ <;> cases Η <;> simp [definition_55, ChapterIII.theorem_142]
abbrev RealMultiplicationIsCommutative := theorem_194

def realOne : RealNumber := .positive (ChapterIII.definition_41 (ChapterII.definition_26 1))

theorem theorem_195 (Ξ : RealNumber) : definition_55 Ξ realOne = Ξ := by
  cases Ξ <;> simp [definition_55, realOne, ChapterIII.definition_41, ChapterIII.theorem_151]
abbrev RealMultiplicationByOne := theorem_195

/-- For nonzero factors, the two possible signs are characterized exactly. -/
theorem theorem_196 (Ξ Η : RealNumber) (hΞ : Ξ ≠ .zero) (hΗ : Η ≠ .zero) :
    (definition_55 Ξ Η = definition_55 (definition_44 Ξ) (definition_44 Η) ↔
      (¬IsNegative Ξ ∧ ¬IsNegative Η) ∨ (IsNegative Ξ ∧ IsNegative Η)) ∧
    (definition_55 Ξ Η = definition_53 (definition_55 (definition_44 Ξ) (definition_44 Η)) ↔
      (IsNegative Ξ ∧ ¬IsNegative Η) ∨ (¬IsNegative Ξ ∧ IsNegative Η)) := by
  cases Ξ <;> cases Η <;>
    simp_all [definition_55, definition_44, definition_53, IsNegative]
abbrev RealProductSignIsDeterminedByFactorSigns := theorem_196

theorem theorem_197 (Ξ Η : RealNumber) :
    definition_55 (definition_53 Ξ) Η = definition_55 Ξ (definition_53 Η) ∧
    definition_55 Ξ (definition_53 Η) = definition_53 (definition_55 Ξ Η) := by
  cases Ξ <;> cases Η <;> exact ⟨rfl, rfl⟩
abbrev RealProductWithOneNegatedFactor := theorem_197

theorem theorem_198 (Ξ Η : RealNumber) :
    definition_55 (definition_53 Ξ) (definition_53 Η) = definition_55 Ξ Η := by
  rw [(theorem_197 Ξ (definition_53 Η)).1, theorem_177]
abbrev RealProductWithBothFactorsNegated := theorem_198

theorem theorem_199 (Ξ Η Ζ : RealNumber) :
    definition_55 (definition_55 Ξ Η) Ζ = definition_55 Ξ (definition_55 Η Ζ) := by
  cases Ξ <;> cases Η <;> cases Ζ <;> simp [definition_55, ChapterIII.theorem_143]
abbrev RealMultiplicationIsAssociative := theorem_199

theorem cut_mul_subtraction (ξ η ζ : Cut) (h : ChapterIII.definition_30 η ζ) :
    ξ *𝚌 ChapterIII.definition_35 η ζ h = ChapterIII.definition_35 (ξ *𝚌 η) (ξ *𝚌 ζ)
      (by simpa only [ChapterIII.theorem_142] using (ChapterIII.theorem_145 η ζ ξ).1 h) := by
  apply (ChapterIII.cut_subtraction_spec _ _ _).2
  rw [← ChapterIII.theorem_144, (ChapterIII.cut_subtraction_spec η ζ h).1]

theorem theorem_200 (ξ η ζ : Cut) :
    definition_55 (.positive ξ) (definition_54 (.positive η) (.positive ζ)) =
      definition_54 (.positive (ξ *𝚌 η)) (.positive (ξ *𝚌 ζ)) := by
  classical
  change definition_55 (.positive ξ) (signedCutDifference η ζ) = signedCutDifference (ξ *𝚌 η) (ξ *𝚌 ζ)
  rcases (ChapterIII.theorem_123 η ζ).1 with he | hg | hl
  · subst ζ
    simp [signedCutDifference_self, definition_55]
  · have hm : ChapterIII.definition_30 (ξ *𝚌 η) (ξ *𝚌 ζ) := by
      simpa only [ChapterIII.theorem_142] using (ChapterIII.theorem_145 η ζ ξ).1 hg
    simp only [signedCutDifference, dif_pos hg, dif_pos hm, definition_55]
    exact congrArg definition_43.positive (cut_mul_subtraction ξ η ζ hg)
  · have hr := ChapterIII.theorem_122 hl
    have hm : ChapterIII.definition_30 (ξ *𝚌 ζ) (ξ *𝚌 η) := by
      simpa only [ChapterIII.theorem_142] using (ChapterIII.theorem_145 ζ η ξ).1 hr
    simp only [signedCutDifference, dif_neg (cut_greater_asymm hr), dif_pos hr,
      dif_neg (cut_greater_asymm hm), dif_pos hm, definition_55]
    exact congrArg definition_43.negative (cut_mul_subtraction ξ ζ η hr)
abbrev PositiveMultiplicationDistributesOverPositiveDifferences := theorem_200

theorem positive_real_mul_add (ξ : Cut) (Η Ζ : RealNumber) :
    definition_55 (.positive ξ) (definition_52 Η Ζ) =
      definition_52 (definition_55 (.positive ξ) Η) (definition_55 (.positive ξ) Ζ) := by
  rcases theorem_184 Η with ⟨a, b, hΗ⟩
  rcases theorem_184 Ζ with ⟨c, d, hΖ⟩
  rw [theorem_185 Η Ζ a b c d hΗ hΖ, theorem_200,
    ChapterIII.theorem_144, ChapterIII.theorem_144]
  symm
  apply theorem_185
  · rw [hΗ]
    exact theorem_200 ξ a b
  · rw [hΖ]
    exact theorem_200 ξ c d

theorem real_neg_mul (Ξ Η : RealNumber) :
    definition_55 (definition_53 Ξ) Η = definition_53 (definition_55 Ξ Η) :=
  (theorem_197 Ξ Η).1.trans (theorem_197 Ξ Η).2

theorem theorem_201 (Ξ Η Ζ : RealNumber) :
    definition_55 Ξ (definition_52 Η Ζ) =
      definition_52 (definition_55 Ξ Η) (definition_55 Ξ Ζ) := by
  cases Ξ with
  | positive ξ => exact positive_real_mul_add ξ Η Ζ
  | zero => rfl
  | negative ξ =>
    have h := congrArg definition_53 (positive_real_mul_add ξ Η Ζ)
    rw [theorem_180, ← real_neg_mul, ← real_neg_mul, ← real_neg_mul] at h
    exact h
abbrev RealMultiplicationDistributesOverAddition := theorem_201

theorem theorem_202 (Ξ Η Ζ : RealNumber) :
    definition_55 Ξ (definition_54 Η Ζ) =
      definition_54 (definition_55 Ξ Η) (definition_55 Ξ Ζ) := by
  simp only [definition_54, theorem_201, (theorem_197 Ξ Ζ).2]
abbrev RealMultiplicationDistributesOverSubtraction := theorem_202

theorem real_difference_mul (Ξ Η Ζ : RealNumber) :
    definition_54 (definition_55 Ξ Ζ) (definition_55 Η Ζ) =
      definition_55 (definition_54 Ξ Η) Ζ := by
  rw [theorem_194 Ξ Ζ, theorem_194 Η Ζ, ← theorem_202, theorem_194]

theorem theorem_203 {Ξ Η : RealNumber} (h : definition_45 Ξ Η) (Ζ : RealNumber) :
    (definition_45 Ζ .zero → definition_45 (definition_55 Ξ Ζ) (definition_55 Η Ζ)) ∧
    (Ζ = .zero → definition_55 Ξ Ζ = definition_55 Η Ζ) ∧
    (definition_46 Ζ .zero → definition_46 (definition_55 Ξ Ζ) (definition_55 Η Ζ)) := by
  have hs := (theorem_182 Ξ Η).1.mpr h
  have hp := theorem_182 (definition_55 Ξ Ζ) (definition_55 Η Ζ)
  rw [real_difference_mul] at hp
  cases hd : definition_54 Ξ Η with
  | zero => simp [hd, definition_45] at hs
  | negative ξ => simp [hd, definition_45] at hs
  | positive ξ =>
    rw [hd] at hp
    refine ⟨fun hz => hp.1.mp ?_, fun hz => hp.2.1.mp ?_, fun hz => hp.2.2.mp ?_⟩
    all_goals cases Ζ <;> simp_all [definition_55, definition_45, definition_46]
abbrev RealMultiplicationComparisonDependsOnFactorSign := @theorem_203

namespace Section4

/-- The compatibility note after Definition 55. -/
theorem unnumbered_supporting_result_p098_l019_o01 (ξ η : Cut) :
    definition_55 (.positive ξ) (.positive η) = .positive (ξ *𝚌 η) := rfl
abbrev RealMultiplicationExtendsCutMultiplication := unnumbered_supporting_result_p098_l019_o01

end Section4

end Landau.FoundationsOfAnalysis.ChapterIV
