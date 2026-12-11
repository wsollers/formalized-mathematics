import Landau.FoundationsOfAnalysis.ChapterII.Addition

/-!
# Multiplication of fractions

Source: SRC-000372, Chapter II §4, printed pp. 31–34 (PDF 45–48).
The operands remain pairs of positive naturals. In particular every multiplier
is positive, so strict comparisons are preserved and cancellation is valid.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterII

local infix:50 " ∼ " => definition_8
local infix:50 " >ₑ " => definition_9
local infix:50 " <ₑ " => definition_10
local infix:50 " ≥ₑ " => definition_11
local infixl:65 " +ₑ " => definition_13

/-- Definition 15: componentwise multiplication of the two positive pairs. -/
def definition_15 (x y : Fraction) : Fraction := (x.1 * y.1, x.2 * y.2)
abbrev FractionMultiplication := definition_15

local infixl:70 " *ₑ " => definition_15

theorem theorem_68 {x y z u : Fraction} (hxy : x ∼ y) (hzu : z ∼ u) :
    (x *ₑ z) ∼ (y *ₑ u) := by
  change x.1 * y.2 = y.1 * x.2 at hxy
  change z.1 * u.2 = u.1 * z.2 at hzu
  have h : (x.1 * y.2) * (z.1 * u.2) = (y.1 * x.2) * (u.1 * z.2) := by
    rw [hxy, hzu]
  simp only [ChapterI.natural_eq_iff, ChapterI.mul_val] at h
  apply ChapterI.natural_ext
  simp only [definition_15, ChapterI.mul_val]
  simp only [Nat.mul_comm, Nat.mul_left_comm] at h ⊢
  exact h
abbrev FractionMultiplicationRespectsEquivalence := @theorem_68

theorem theorem_69 (x y : Fraction) : (x *ₑ y) ∼ (y *ₑ x) := by
  apply ChapterI.natural_ext
  simp only [definition_15, ChapterI.mul_val, Nat.mul_comm]
abbrev FractionMultiplicationIsCommutative := theorem_69

theorem theorem_70 (x y z : Fraction) : ((x *ₑ y) *ₑ z) ∼ (x *ₑ (y *ₑ z)) := by
  apply ChapterI.natural_ext
  simp only [definition_15, ChapterI.mul_val, Nat.mul_assoc]
abbrev FractionMultiplicationIsAssociative := theorem_70

theorem theorem_71 (x y z : Fraction) : (x *ₑ (y +ₑ z)) ∼ ((x *ₑ y) +ₑ (x *ₑ z)) := by
  apply ChapterI.natural_ext
  simp only [definition_15, definition_13, ChapterI.mul_val, ChapterI.add_val,
    Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm]
abbrev FractionMultiplicationDistributesOverAddition := theorem_71

theorem theorem_72 (x y z : Fraction) :
    (x >ₑ y → (x *ₑ z) >ₑ (y *ₑ z)) ∧
    (x ∼ y → (x *ₑ z) ∼ (y *ₑ z)) ∧
    (x <ₑ y → (x *ₑ z) <ₑ (y *ₑ z)) := by
  have greater (a b : Fraction) (h : a >ₑ b) : (a *ₑ z) >ₑ (b *ₑ z) := by
    have hs := (ChapterI.theorem_32 (a.1 * b.2) (b.1 * a.2) (z.1 * z.2)).1 h
    simp only [ChapterI.lt_iff_val, ChapterI.mul_val] at hs
    change (b.1 * z.1) * (a.2 * z.2) < (a.1 * z.1) * (b.2 * z.2)
    simp only [ChapterI.lt_iff_val, ChapterI.mul_val]
    simp only [Nat.mul_comm, Nat.mul_left_comm] at hs ⊢
    exact hs
  exact ⟨greater x y, fun h => theorem_68 h (theorem_37 z),
    fun h => theorem_42 (greater y x (theorem_43 h))⟩
abbrev FractionMultiplicationPreservesComparison := theorem_72

theorem theorem_73 (x y z : Fraction) :
    ((x *ₑ z) >ₑ (y *ₑ z) → x >ₑ y) ∧
    ((x *ₑ z) ∼ (y *ₑ z) → x ∼ y) ∧
    ((x *ₑ z) <ₑ (y *ₑ z) → x <ₑ y) := by
  have h := theorem_72 x y z
  have hxy := theorem_41 x y
  have hsum := theorem_41 (x *ₑ z) (y *ₑ z)
  simp only [ExactlyOneOfThree] at hxy hsum
  constructor
  · intro hs
    rcases hxy.1 with he | hg | hl
    · exact False.elim (hsum.2.1 ⟨h.2.1 he, hs⟩)
    · exact hg
    · exact False.elim (hsum.2.2.2 ⟨hs, h.2.2 hl⟩)
  · constructor
    · intro hs
      rcases hxy.1 with he | hg | hl
      · exact he
      · exact False.elim (hsum.2.1 ⟨hs, h.1 hg⟩)
      · exact False.elim (hsum.2.2.1 ⟨hs, h.2.2 hl⟩)
    · intro hs
      rcases hxy.1 with he | hg | hl
      · exact False.elim (hsum.2.2.1 ⟨h.2.1 he, hs⟩)
      · exact False.elim (hsum.2.2.2 ⟨h.1 hg, hs⟩)
      · exact hl
abbrev FractionMultiplicationReflectsComparison := theorem_73

theorem theorem_74 {x y z u : Fraction} (hxy : x >ₑ y) (hzu : z >ₑ u) :
    (x *ₑ z) >ₑ (y *ₑ u) := by
  have h₁ := (theorem_72 x y z).1 hxy
  have h₂ := theorem_44 ((theorem_72 z u y).1 hzu) (theorem_69 z y) (theorem_69 u y)
  exact theorem_43 (theorem_50 (theorem_42 h₂) (theorem_42 h₁))
abbrev FractionMultiplicationPreservesTwoStrictInequalities := @theorem_74

theorem theorem_75 {x y z u : Fraction}
    (h : (x ≥ₑ y ∧ z >ₑ u) ∨ (x >ₑ y ∧ z ≥ₑ u)) :
    (x *ₑ z) >ₑ (y *ₑ u) := by
  rcases h with ⟨hxy, hzu⟩ | ⟨hxy, hzu⟩
  · rcases hxy with hxy | hxy
    · exact theorem_74 hxy hzu
    · exact theorem_44 ((theorem_72 z u x).1 hzu) (theorem_69 z x)
        (theorem_39 (theorem_69 u x) (theorem_68 hxy (theorem_37 u)))
  · rcases hzu with hzu | hzu
    · exact theorem_74 hxy hzu
    · exact theorem_44 ((theorem_72 x y z).1 hxy) (theorem_37 _)
        (theorem_68 (theorem_37 y) hzu)
abbrev FractionMultiplicationPreservesMixedInequalities := @theorem_75

theorem theorem_76 {x y z u : Fraction} (hxy : x ≥ₑ y) (hzu : z ≥ₑ u) :
    (x *ₑ z) ≥ₑ (y *ₑ u) := by
  rcases hxy with hxy | hxy
  · exact Or.inl (theorem_75 (Or.inr ⟨hxy, hzu⟩))
  · rcases hzu with hzu | hzu
    · exact Or.inl (theorem_75 (Or.inl ⟨Or.inr hxy, hzu⟩))
    · exact Or.inr (theorem_68 hxy hzu)
abbrev FractionMultiplicationPreservesNonStrictOrder := @theorem_76

namespace Section4

/-- The explicit quotient candidate in Theorem 77, printed p. 34, PDF 48, line 62. -/
def unnumbered_definition_p048_l062_o01 (x y : Fraction) : Fraction :=
  (x.1 * y.2, x.2 * y.1)
abbrev FractionQuotientCandidate := unnumbered_definition_p048_l062_o01

/-- Verification of the candidate, PDF 48, line 66. -/
theorem unnumbered_supporting_result_p048_l066_o01 (x y : Fraction) :
    (y *ₑ FractionQuotientCandidate x y) ∼ x := by
  apply ChapterI.natural_ext
  simp only [FractionQuotientCandidate, unnumbered_definition_p048_l062_o01,
    definition_15, ChapterI.mul_val, Nat.mul_comm, Nat.mul_left_comm]
abbrev FractionQuotientCandidateSolvesMultiplication := unnumbered_supporting_result_p048_l066_o01

end Section4

/-- Theorem 77, printed p. 34 (PDF 48). Every fraction is positive, so the
explicit solution requires no additional nonzero hypothesis. -/
theorem theorem_77 (x y : Fraction) :
    (∃ u, (y *ₑ u) ∼ x) ∧
    (∀ v w, (y *ₑ v) ∼ x → (y *ₑ w) ∼ x → v ∼ w) := by
  constructor
  · exact ⟨Section4.FractionQuotientCandidate x y,
      Section4.FractionQuotientCandidateSolvesMultiplication x y⟩
  · intro v w hv hw
    apply (theorem_73 v w y).2.1
    exact theorem_39 (theorem_69 v y)
      (theorem_39 hv (theorem_39 (theorem_38 hw) (theorem_69 y w)))
abbrev FractionDivisionExistsAndIsUniqueUpToEquivalence := theorem_77

namespace Section4

/-- Preliminary remark to Theorem 68 (PDF 45, line 39). -/
theorem unnumbered_supporting_result_p045_l039_o01 {x y z u : Fraction}
    (hxy : Section1.FractionEquivalenceClass x = Section1.FractionEquivalenceClass y)
    (hzu : Section1.FractionEquivalenceClass z = Section1.FractionEquivalenceClass u) :
    Section1.FractionEquivalenceClass (x *ₑ z) =
      Section1.FractionEquivalenceClass (y *ₑ u) :=
  (Section1.EquivalenceIffSameClass _ _).mp
    (theorem_68 ((Section1.EquivalenceIffSameClass _ _).mpr hxy)
      ((Section1.EquivalenceIffSameClass _ _).mpr hzu))
abbrev ProductClassDependsOnlyOnFactorClasses := @unnumbered_supporting_result_p045_l039_o01

end Section4

end Landau.FoundationsOfAnalysis.ChapterII
