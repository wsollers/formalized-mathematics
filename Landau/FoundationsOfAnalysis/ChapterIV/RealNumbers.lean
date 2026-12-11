import Landau.FoundationsOfAnalysis.ChapterIII.Irrationality

/-!
# Signed real numbers

Source: SRC-000372, Chapter IV §1, printed p. 69 (PDF 83).
The three constructors implement Landau's disjoint positive, zero, and negative
cases. Their magnitudes are the actual cuts constructed in Chapter III.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterIV

/-- Definition 43: positive cuts, a new zero, and a disjoint negative copy. -/
inductive definition_43 where
  | positive : ChapterIII.Cut → definition_43
  | zero : definition_43
  | negative : ChapterIII.Cut → definition_43
abbrev RealNumber := definition_43

/-- Sign predicates refer to the constructors, independently of the later order. -/
def IsPositive : RealNumber → Prop
  | .positive _ => True
  | _ => False

def IsNegative : RealNumber → Prop
  | .negative _ => True
  | _ => False

theorem theorem_163 (Ξ : RealNumber) : Ξ = Ξ := rfl
abbrev RealEqualityIsReflexive := theorem_163

theorem theorem_164 {Ξ Η : RealNumber} (h : Ξ = Η) : Η = Ξ := h.symm
abbrev RealEqualityIsSymmetric := @theorem_164

theorem theorem_165 {Ξ Η Ζ : RealNumber} (h₁ : Ξ = Η) (h₂ : Η = Ζ) : Ξ = Ζ :=
  h₁.trans h₂
abbrev RealEqualityIsTransitive := @theorem_165

namespace Section1

/-- Equality is identity in the newly constructed real-number domain. -/
def unnumbered_definition_p083_l030_o01 (Ξ Η : RealNumber) : Prop := Ξ = Η
abbrev RealNumberEquality := unnumbered_definition_p083_l030_o01

/-- Inequality is the negation of real-number identity. -/
def unnumbered_definition_p083_l030_o02 (Ξ Η : RealNumber) : Prop := Ξ ≠ Η
abbrev RealNumberInequality := unnumbered_definition_p083_l030_o02

/-- The equality dichotomy stated immediately before Theorem 163. -/
theorem unnumbered_supporting_result_p083_l031_o01 (Ξ Η : RealNumber) :
    (Ξ = Η ∨ Ξ ≠ Η) ∧ ¬(Ξ = Η ∧ Ξ ≠ Η) := by
  classical
  exact ⟨Classical.em _, fun ⟨he, hn⟩ => hn he⟩
abbrev RealEqualityDichotomy := unnumbered_supporting_result_p083_l031_o01

end Section1

end Landau.FoundationsOfAnalysis.ChapterIV
