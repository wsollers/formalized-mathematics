import Landau.FoundationsOfAnalysis.ChapterIV.Dedekind

/-!
# Complex numbers as ordered pairs

Source: SRC-000372, Chapter V §1, printed p. 92 (PDF 106).
The coordinates are the signed real numbers constructed in Chapter IV.
Native product equality is exactly componentwise equality, as in Definition 57.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterV

def definition_57 := ChapterIV.RealNumber × ChapterIV.RealNumber
abbrev ComplexNumber := definition_57

theorem theorem_206 (x : ComplexNumber) : x = x := rfl
abbrev ComplexEqualityIsReflexive := theorem_206

theorem theorem_207 {x y : ComplexNumber} (h : x = y) : y = x := h.symm
abbrev ComplexEqualityIsSymmetric := @theorem_207

theorem theorem_208 {x y z : ComplexNumber} (h₁ : x = y) (h₂ : y = z) : x = z := h₁.trans h₂
abbrev ComplexEqualityIsTransitive := @theorem_208

def definition_58 : ComplexNumber := (.zero, .zero)
abbrev ComplexZero := definition_58

def definition_59 : ComplexNumber := (ChapterIV.realOne, .zero)
abbrev ComplexOne := definition_59

namespace Section1

theorem unnumbered_supporting_result_p106_l028_o01 (x y : ComplexNumber) :
    (x = y ∨ x ≠ y) ∧ ¬(x = y ∧ x ≠ y) :=
  ⟨Classical.em _, fun ⟨he, hn⟩ => hn he⟩
abbrev ComplexEqualityDichotomy := unnumbered_supporting_result_p106_l028_o01

end Section1

end Landau.FoundationsOfAnalysis.ChapterV
