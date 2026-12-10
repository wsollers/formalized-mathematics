import Landau.FoundationsOfAnalysis.ChapterI.Multiplication

/-!
# Unnumbered definitions and supporting results in Chapter I

Identifiers encode chapter/section through the namespace and source order through
PDF page, Librarian line, and within-line order. These are project identifiers,
not original theorem numbers. Typographic conventions are documented separately.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterI
namespace Section1

/-- The natural-number domain, printed p. 1 (PDF 15), lines 7–10. -/
abbrev unnumbered_definition_p015_l007_o01 := Natural
abbrev NaturalNumberDomain := unnumbered_definition_p015_l007_o01

/-- Equality is identity, printed p. 1 (PDF 15), lines 15–20. -/
def unnumbered_definition_p015_l015_o01 (x y : Natural) : Prop := x = y
abbrev NaturalNumberEquality := unnumbered_definition_p015_l015_o01

/-- Inequality is nonidentity, printed p. 1 (PDF 15), lines 21–24. -/
def unnumbered_definition_p015_l021_o01 (x y : Natural) : Prop := x ≠ y
abbrev NaturalNumberInequality := unnumbered_definition_p015_l021_o01

/-- Original local label 1), not Theorem 1. -/
theorem unnumbered_supporting_result_p015_l026_o01 (x : Natural) : x = x := rfl
abbrev EqualityIsReflexive := unnumbered_supporting_result_p015_l026_o01

/-- Original local label 2). -/
theorem unnumbered_supporting_result_p015_l031_o01 {x y : Natural} (h : x = y) : y = x :=
  h.symm
abbrev EqualityIsSymmetric := @unnumbered_supporting_result_p015_l031_o01

/-- Original local label 3). -/
theorem unnumbered_supporting_result_p015_l037_o01 {x y z : Natural}
    (hxy : x = y) (hyz : y = z) : x = z := hxy.trans hyz
abbrev EqualityIsTransitive := @unnumbered_supporting_result_p015_l037_o01

/-- Consequences of the chained equality, printed p. 2 (PDF 16), lines 5–12. -/
theorem unnumbered_supporting_result_p016_l010_o01 {a b c d : Natural}
    (hab : a = b) (hbc : b = c) (hcd : c = d) : a = c ∧ a = d ∧ b = d :=
  ⟨hab.trans hbc, (hab.trans hbc).trans hcd, hbc.trans hcd⟩
abbrev ChainedEqualityConsequences := @unnumbered_supporting_result_p016_l010_o01

/-- Equality is respected by successor, printed p. 2 (PDF 16), lines 29–37. -/
theorem unnumbered_supporting_result_p016_l029_o01 {x y : Natural} (h : x = y) :
    successor x = successor y := congrArg successor h
abbrev SuccessorRespectsEquality := @unnumbered_supporting_result_p016_l029_o01

end Section1
namespace Section3

/-- Reversed transitivity in the preliminary remark to Theorem 15. -/
theorem unnumbered_supporting_result_p024_l028_o01 {x y z : Natural}
    (hxy : x > y) (hyz : y > z) : x > z := theorem_15 hyz hxy
abbrev GreaterThanIsTransitive := @unnumbered_supporting_result_p024_l028_o01

/-- Consequences of a mixed chain, printed p. 11 (PDF 25), lines 11–20. -/
theorem unnumbered_supporting_result_p025_l017_o01 {a b c d : Natural}
    (hab : a < b) (hbc : b ≤ c) (hcd : c < d) : a < c ∧ a < d ∧ b < d := by
  have hac := theorem_16 (Or.inr ⟨hab, hbc⟩)
  exact ⟨hac, theorem_15 hac hcd, theorem_16 (Or.inl ⟨hbc, hcd⟩)⟩
abbrev ChainedInequalityConsequences := @unnumbered_supporting_result_p025_l017_o01

/-- "Least" includes membership and strict comparison with each other member. -/
def unnumbered_definition_p027_l020_o01 (P : Natural → Prop) (m : Natural) : Prop :=
  P m ∧ ∀ x, P x → x ≠ m → m < x
abbrev LeastElement := unnumbered_definition_p027_l020_o01

end Section3
namespace Section4

/-- Right distributivity in the preliminary remark to Theorem 30. -/
theorem unnumbered_supporting_result_p030_l016_o01 (x y z : Natural) :
    (y + z) * x = y * x + z * x := by
  rw [theorem_29 (y + z) x, theorem_30, theorem_29 x y, theorem_29 x z]
abbrev AdditionMultipliedOnRight := unnumbered_supporting_result_p030_l016_o01

end Section4
end Landau.FoundationsOfAnalysis.ChapterI
