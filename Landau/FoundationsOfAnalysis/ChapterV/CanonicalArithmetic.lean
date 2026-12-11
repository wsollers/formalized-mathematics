import Landau.FoundationsOfAnalysis.ChapterV.RealIdentification

/-!
# Arithmetic in canonical complex notation

Unnumbered source definitions and formulas: SRC-000372, Chapter V §10,
printed pp. 132–134 (PDF 146–148). The synthetic identifiers are editorial;
Landau does not assign theorem numbers to these concluding formulas.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterV

open ChapterIV (RealNumber)
local infixl:65 " +ᵣ " => ChapterIV.definition_52
local infixl:65 " -ᵣ " => ChapterIV.definition_54
local infixl:70 " *ᵣ " => ChapterIV.definition_55

def RealComplex := {z : ComplexNumber // IsRealComplex z}

noncomputable def canonicalForm (a b : RealNumber) : ComplexNumber :=
  definition_60 (definition_72 a) (definition_63 (definition_72 b) definition_73)

theorem canonicalForm_eq_pair (a b : RealNumber) : canonicalForm a b = (a, b) :=
  complex_cartesian_form a b

theorem canonicalForm_ne_zero (a b : RealNumber) (h : ¬ (a = .zero ∧ b = .zero)) :
    canonicalForm a b ≠ definition_58 := by
  intro he
  rw [canonicalForm_eq_pair] at he
  exact h ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩

theorem sumSquares_ne_zero (a b : RealNumber) (h : ¬ (a = .zero ∧ b = .zero)) :
    a *ᵣ a +ᵣ b *ᵣ b ≠ ChapterIV.definition_43.zero :=
  fun he => h ((real_sum_squares_eq_zero a b).mp he)

theorem complex_divide_by_real_pair (a b D : RealNumber) (hD : D ≠ .zero) :
    definition_64 (a, b) (D, .zero) (real_pair_ne_zero D hD) =
      (ChapterIV.definition_56 a D hD, ChapterIV.definition_56 b D hD) := by
  apply Eq.symm
  apply (complex_division_spec _ _ _).2
  apply Prod.ext
  · change (D *ᵣ ChapterIV.definition_56 a D hD) +ᵣ .zero = a
    rw [(ChapterIV.real_division_spec a D hD).1, ChapterIV.real_add_zero]
  · change (D *ᵣ ChapterIV.definition_56 b D hD) +ᵣ .zero = b
    rw [(ChapterIV.real_division_spec b D hD).1, ChapterIV.real_add_zero]

namespace Section10

/-- Greater-than is defined on the embedded reals, not all complex numbers. -/
def unnumbered_definition_p146_l036_o01 (x y : RealComplex) : Prop :=
  ChapterIV.definition_45 x.val.1 y.val.1
abbrev EmbeddedRealGreaterThan := unnumbered_definition_p146_l036_o01

def unnumbered_definition_p146_l037_o01 (x y : RealComplex) : Prop :=
  ChapterIV.definition_46 x.val.1 y.val.1
abbrev EmbeddedRealLessThan := unnumbered_definition_p146_l037_o01

theorem unnumbered_supporting_result_p147_l033_o01 (a b c d : RealNumber) :
    canonicalForm a b = canonicalForm c d ↔ a = c ∧ b = d := by
  rw [canonicalForm_eq_pair, canonicalForm_eq_pair]
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · rintro ⟨rfl, rfl⟩
    rfl
abbrev CanonicalRepresentationPreservesAndReflectsEquality := unnumbered_supporting_result_p147_l033_o01

theorem unnumbered_supporting_result_p147_l038_o01 (a b c d : RealNumber) :
    definition_60 (canonicalForm a b) (canonicalForm c d) = canonicalForm (a +ᵣ c) (b +ᵣ d) := by
  simp only [canonicalForm_eq_pair]
  rfl
abbrev CanonicalAddition := unnumbered_supporting_result_p147_l038_o01

theorem unnumbered_supporting_result_p147_l039_o01 (a b c d : RealNumber) :
    definition_61 (canonicalForm a b) (canonicalForm c d) = canonicalForm (a -ᵣ c) (b -ᵣ d) := by
  simp only [canonicalForm_eq_pair]
  rfl
abbrev CanonicalSubtraction := unnumbered_supporting_result_p147_l039_o01

theorem unnumbered_supporting_result_p147_l040_o01 (a b c d : RealNumber) :
    definition_63 (canonicalForm a b) (canonicalForm c d) =
      canonicalForm (a *ᵣ c -ᵣ b *ᵣ d) (a *ᵣ d +ᵣ b *ᵣ c) := by
  simp only [canonicalForm_eq_pair]
  rfl
abbrev CanonicalMultiplication := unnumbered_supporting_result_p147_l040_o01

theorem unnumbered_supporting_result_p148_l005_o01 (a b c d : RealNumber)
    (h : ¬ (c = .zero ∧ d = .zero)) :
    definition_64 (canonicalForm a b) (canonicalForm c d) (canonicalForm_ne_zero c d h) =
      canonicalForm
        (ChapterIV.definition_56 (a *ᵣ c +ᵣ b *ᵣ d) (c *ᵣ c +ᵣ d *ᵣ d) (sumSquares_ne_zero c d h))
        (ChapterIV.definition_56 (ChapterIV.definition_53 (a *ᵣ d) +ᵣ b *ᵣ c)
          (c *ᵣ c +ᵣ d *ᵣ d) (sumSquares_ne_zero c d h)) := by
  have hy := canonicalForm_ne_zero c d h
  have hc : definition_65 (canonicalForm c d) ≠ definition_58 := fun he => hy ((theorem_258 _).mp he)
  have he := (theorem_246 (canonicalForm a b) (canonicalForm c d) (definition_65 (canonicalForm c d)) hy hc).symm
  simp only [complex_mul_conjugate, canonicalForm_eq_pair] at he
  simp only [definition_63, definition_65, (ChapterIV.theorem_197 _ _).2,
    ChapterIV.definition_54, ChapterIV.theorem_177] at he
  rw [complex_divide_by_real_pair _ _ _ (sumSquares_ne_zero c d h)] at he
  simpa only [canonicalForm_eq_pair] using he
abbrev CanonicalDivision := unnumbered_supporting_result_p148_l005_o01

end Section10

end Landau.FoundationsOfAnalysis.ChapterV
