import Landau.FoundationsOfAnalysis.ChapterV.Multiplication

/-!
# Complex division

Source: SRC-000372, Chapter V §3, printed pp. 99–100 (PDF 113–114).
The inverse uses the two real coordinates divided by their sum of squares,
with the second quotient negated. The denominator is proved nonzero.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterV

open ChapterIV (RealNumber)
local infixl:65 " +ᵣ " => ChapterIV.definition_52
local infixl:65 " -ᵣ " => ChapterIV.definition_54
local infixl:70 " *ᵣ " => ChapterIV.definition_55

theorem real_mul_quotient_cancel (a b D : RealNumber) (hD : D ≠ .zero) :
    D *ᵣ (a *ᵣ ChapterIV.definition_56 b D hD) = a *ᵣ b := by
  rw [real_mul_left_comm, (ChapterIV.real_division_spec b D hD).1]

theorem complex_inverse_exists (y : ComplexNumber) (hy : y ≠ definition_58) :
    ∃ I, definition_63 y I = definition_59 := by
  let D := y.1 *ᵣ y.1 +ᵣ y.2 *ᵣ y.2
  have hD : D ≠ ChapterIV.definition_43.zero := by
    intro h
    rcases (real_sum_squares_eq_zero _ _).mp h with ⟨h₁, h₂⟩
    exact hy (Prod.ext h₁ h₂)
  let q₁ := ChapterIV.definition_56 y.1 D hD
  let q₂ := ChapterIV.definition_56 y.2 D hD
  have hpos (a b : RealNumber) := real_mul_quotient_cancel a b D hD
  have hneg (a b : RealNumber) :
      D *ᵣ (a *ᵣ ChapterIV.definition_53 (ChapterIV.definition_56 b D hD)) =
        ChapterIV.definition_53 (a *ᵣ b) := by
    rw [(ChapterIV.theorem_197 a _).2, (ChapterIV.theorem_197 D _).2, hpos]
  refine ⟨(q₁, ChapterIV.definition_53 q₂), ?_⟩
  apply Prod.ext
  · change y.1 *ᵣ q₁ -ᵣ y.2 *ᵣ ChapterIV.definition_53 q₂ = ChapterIV.realOne
    apply ChapterIV.real_mul_left_cancel D hD
    rw [ChapterIV.theorem_202, hpos, hneg, ChapterIV.theorem_195]
    simp only [ChapterIV.definition_54, ChapterIV.theorem_177]
    rfl
  · change y.1 *ᵣ ChapterIV.definition_53 q₂ +ᵣ y.2 *ᵣ q₁ = ChapterIV.definition_43.zero
    apply ChapterIV.real_mul_left_cancel D hD
    rw [ChapterIV.theorem_201, hneg, hpos, real_mul_zero,
      ChapterIV.theorem_194 y.2 y.1, ChapterIV.theorem_175, ChapterIV.theorem_179]

theorem complex_mul_left_cancel (y : ComplexNumber) (hy : y ≠ definition_58)
    {x z : ComplexNumber} (h : definition_63 y x = definition_63 y z) : x = z := by
  have hz : definition_63 y (definition_61 x z) = definition_58 := by
    rw [theorem_228, h]
    exact (theorem_213 _ _).mpr rfl
  exact (theorem_213 x z).mp (((theorem_221 _ _).mp hz).resolve_left hy)

theorem theorem_229 (x y : ComplexNumber) (hy : y ≠ definition_58) :
    UniqueExists (fun u => definition_63 y u = x) := by
  rcases complex_inverse_exists y hy with ⟨I, hI⟩
  have hs : definition_63 y (definition_63 I x) = x := by
    rw [← theorem_226, hI, theorem_220, theorem_222]
  exact ⟨definition_63 I x, hs, fun u hu => complex_mul_left_cancel y hy (hu.trans hs.symm)⟩
abbrev NonzeroComplexDivisionHasUniqueSolution := theorem_229

noncomputable def definition_64 (x y : ComplexNumber) (hy : y ≠ definition_58) : ComplexNumber :=
  Classical.choose (theorem_229 x y hy)
noncomputable abbrev ComplexQuotient := definition_64

theorem complex_division_spec (x y : ComplexNumber) (hy : y ≠ definition_58) :
    definition_63 y (definition_64 x y hy) = x ∧
    ∀ u, definition_63 y u = x → u = definition_64 x y hy :=
  Classical.choose_spec (theorem_229 x y hy)

end Landau.FoundationsOfAnalysis.ChapterV
