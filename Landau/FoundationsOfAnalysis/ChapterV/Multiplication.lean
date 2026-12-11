import Landau.FoundationsOfAnalysis.ChapterV.Addition

/-!
# Complex multiplication

Source: SRC-000372, Chapter V §3, printed pp. 96–99 (PDF 110–113).
The product is the source's explicit pair formula. Algebraic normalization below
uses only the already proved real arithmetic laws.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterV

open ChapterIV (RealNumber)
local infixl:65 " +ᵣ " => ChapterIV.definition_52
local infixl:65 " -ᵣ " => ChapterIV.definition_54
local infixl:70 " *ᵣ " => ChapterIV.definition_55

noncomputable def definition_63 (x y : ComplexNumber) : ComplexNumber :=
  (x.1 *ᵣ y.1 -ᵣ x.2 *ᵣ y.2, x.1 *ᵣ y.2 +ᵣ x.2 *ᵣ y.1)
noncomputable abbrev ComplexMultiplication := definition_63

theorem theorem_220 (x y : ComplexNumber) : definition_63 x y = definition_63 y x := by
  apply Prod.ext <;> simp [definition_63, ChapterIV.theorem_194, ChapterIV.theorem_175]
abbrev ComplexMultiplicationIsCommutative := theorem_220

theorem real_mul_add_right (a b c : RealNumber) : (a +ᵣ b) *ᵣ c = a *ᵣ c +ᵣ b *ᵣ c := by
  rw [ChapterIV.theorem_194, ChapterIV.theorem_201,
    ChapterIV.theorem_194 c a, ChapterIV.theorem_194 c b]

theorem real_mul_left_comm (a b c : RealNumber) : a *ᵣ (b *ᵣ c) = b *ᵣ (a *ᵣ c) := by
  rw [← ChapterIV.theorem_199, ChapterIV.theorem_194 a b, ChapterIV.theorem_199]

theorem real_mul_zero (a : RealNumber) : a *ᵣ .zero = .zero := by
  cases a <;> rfl

theorem real_sum_squares_eq_zero (a b : RealNumber) :
    a *ᵣ a +ᵣ b *ᵣ b = .zero ↔ a = .zero ∧ b = .zero := by
  cases a <;> cases b <;> simp [ChapterIV.definition_55, ChapterIV.definition_52]

theorem complex_mul_zero (x : ComplexNumber) : definition_63 x definition_58 = definition_58 := by
  simp [definition_63, definition_58, real_mul_zero, ChapterIV.definition_54,
    ChapterIV.definition_53, ChapterIV.definition_52]

theorem theorem_221 (x y : ComplexNumber) :
    definition_63 x y = definition_58 ↔ x = definition_58 ∨ y = definition_58 := by
  classical
  constructor
  · intro h
    by_cases hy : y = definition_58
    · exact Or.inr hy
    · have hden : y.1 *ᵣ y.1 +ᵣ y.2 *ᵣ y.2 ≠ .zero := by
        intro hz
        rcases (real_sum_squares_eq_zero _ _).mp hz with ⟨h₁, h₂⟩
        exact hy (Prod.ext h₁ h₂)
      have h₁ : x.1 *ᵣ y.1 = x.2 *ᵣ y.2 :=
        (ChapterIV.theorem_182 _ _).2.1.mp (congrArg Prod.fst h)
      have h₂ : x.1 *ᵣ y.2 +ᵣ x.2 *ᵣ y.1 = .zero := congrArg Prod.snd h
      have hz : x.1 *ᵣ (y.1 *ᵣ y.1 +ᵣ y.2 *ᵣ y.2) = .zero := by
        calc
          x.1 *ᵣ (y.1 *ᵣ y.1 +ᵣ y.2 *ᵣ y.2) =
              (x.1 *ᵣ y.1) *ᵣ y.1 +ᵣ (x.1 *ᵣ y.2) *ᵣ y.2 := by
            rw [ChapterIV.theorem_201, ← ChapterIV.theorem_199, ← ChapterIV.theorem_199]
          _ = (x.2 *ᵣ y.2) *ᵣ y.1 +ᵣ (x.1 *ᵣ y.2) *ᵣ y.2 := by rw [h₁]
          _ = (x.1 *ᵣ y.2 +ᵣ x.2 *ᵣ y.1) *ᵣ y.2 := by
            simp only [ChapterIV.theorem_201, ChapterIV.theorem_194,
              real_mul_left_comm, ChapterIV.theorem_175]
          _ = .zero := by rw [h₂]; rfl
      have hx₁ : x.1 = .zero := ((ChapterIV.theorem_192 _ _).mp hz).resolve_right hden
      have hx₂ : x.2 = .zero := by
        have hz₂ : x.2 *ᵣ y.2 = .zero := by rw [← h₁, hx₁]; rfl
        have hz₁ : x.2 *ᵣ y.1 = .zero := by simpa only [hx₁, ChapterIV.definition_55, ChapterIV.definition_52] using h₂
        rcases (ChapterIV.theorem_192 _ _).mp hz₁ with hx | hy₁
        · exact hx
        · rcases (ChapterIV.theorem_192 _ _).mp hz₂ with hx | hy₂
          · exact hx
          · exact False.elim (hy (Prod.ext hy₁ hy₂))
      exact Or.inl (Prod.ext hx₁ hx₂)
  · rintro (rfl | rfl)
    · rw [theorem_220, complex_mul_zero]
    · exact complex_mul_zero _
abbrev ComplexProductIsZeroExactlyWhenFactorIsZero := theorem_221

theorem theorem_222 (x : ComplexNumber) : definition_63 x definition_59 = x := by
  apply Prod.ext <;>
    simp only [definition_63, definition_59, ChapterIV.theorem_195, real_mul_zero,
      ChapterIV.definition_54, ChapterIV.definition_53, ChapterIV.real_add_zero] <;> rfl
abbrev ComplexMultiplicationByOne := theorem_222

theorem complex_neg_mul (x y : ComplexNumber) :
    definition_63 (definition_62 x) y = definition_62 (definition_63 x y) := by
  apply Prod.ext
  · change ChapterIV.definition_53 x.1 *ᵣ y.1 -ᵣ ChapterIV.definition_53 x.2 *ᵣ y.2 =
      ChapterIV.definition_53 (x.1 *ᵣ y.1 -ᵣ x.2 *ᵣ y.2)
    simp only [ChapterIV.definition_54, ChapterIV.real_neg_mul, ChapterIV.theorem_180, ChapterIV.theorem_177]
  · change ChapterIV.definition_53 x.1 *ᵣ y.2 +ᵣ ChapterIV.definition_53 x.2 *ᵣ y.1 =
      ChapterIV.definition_53 (x.1 *ᵣ y.2 +ᵣ x.2 *ᵣ y.1)
    simp only [ChapterIV.real_neg_mul, ChapterIV.theorem_180]

theorem theorem_223 (x : ComplexNumber) : definition_63 x (definition_62 definition_59) = definition_62 x := by
  rw [theorem_220, complex_neg_mul, theorem_220 definition_59 x, theorem_222]
abbrev ComplexMultiplicationByNegativeOne := theorem_223

theorem theorem_224 (x y : ComplexNumber) :
    definition_63 (definition_62 x) y = definition_63 x (definition_62 y) ∧
    definition_63 x (definition_62 y) = definition_62 (definition_63 x y) := by
  have h : definition_63 x (definition_62 y) = definition_62 (definition_63 x y) := by
    rw [theorem_220, complex_neg_mul, theorem_220 y x]
  exact ⟨(complex_neg_mul x y).trans h.symm, h⟩
abbrev ComplexProductWithOneNegatedFactor := theorem_224

theorem theorem_225 (x y : ComplexNumber) :
    definition_63 (definition_62 x) (definition_62 y) = definition_63 x y := by
  rw [(theorem_224 x (definition_62 y)).1, theorem_215]
abbrev ComplexProductWithBothFactorsNegated := theorem_225

theorem theorem_226 (x y z : ComplexNumber) :
    definition_63 (definition_63 x y) z = definition_63 x (definition_63 y z) := by
  apply Prod.ext <;>
    simp only [definition_63, ChapterIV.definition_54,
      ChapterIV.theorem_201,
      (ChapterIV.theorem_197 _ _).2, ChapterIV.theorem_180,
      ChapterIV.theorem_194, real_mul_left_comm,
      ChapterIV.theorem_186, ChapterIV.theorem_175, ChapterIV.real_add_left_comm]
abbrev ComplexMultiplicationIsAssociative := theorem_226

theorem theorem_227 (x y z : ComplexNumber) :
    definition_63 x (definition_60 y z) = definition_60 (definition_63 x y) (definition_63 x z) := by
  apply Prod.ext <;>
    simp only [definition_63, definition_60, ChapterIV.definition_54,
      ChapterIV.theorem_201, ChapterIV.theorem_180, ChapterIV.theorem_186,
      ChapterIV.real_add_left_comm]
abbrev ComplexMultiplicationDistributesOverAddition := theorem_227

theorem theorem_228 (x y z : ComplexNumber) :
    definition_63 x (definition_61 y z) = definition_61 (definition_63 x y) (definition_63 x z) := by
  rw [theorem_218, theorem_227, (theorem_224 x z).2, ← theorem_218]
abbrev ComplexMultiplicationDistributesOverSubtraction := theorem_228

namespace Section3

/-- The temporary three-term abbreviation in the proof of Theorem 226. -/
noncomputable def unnumbered_definition_p112_l011_o01 (A B C : RealNumber) : RealNumber :=
  (A +ᵣ B) +ᵣ C
noncomputable abbrev RealTripleSum := unnumbered_definition_p112_l011_o01

def unnumbered_definition_p112_l011_o02 (A B C : RealNumber) : RealNumber := (A *ᵣ B) *ᵣ C
abbrev RealTripleProduct := unnumbered_definition_p112_l011_o02

theorem unnumbered_supporting_result_p112_l016_o01 (A B C : RealNumber) :
    A +ᵣ (B +ᵣ C) = unnumbered_definition_p112_l011_o01 A B C ∧
    A *ᵣ (B *ᵣ C) = unnumbered_definition_p112_l011_o02 A B C :=
  ⟨(ChapterIV.theorem_186 A B C).symm, (ChapterIV.theorem_199 A B C).symm⟩
abbrev RealTripleAbbreviationsAllowEitherAssociation := unnumbered_supporting_result_p112_l016_o01

end Section3

end Landau.FoundationsOfAnalysis.ChapterV
