import Landau.FoundationsOfAnalysis.ChapterII.Order

/-!
# Addition of fractions

Source: SRC-000372, Chapter II §3, printed pp. 26–27 (PDF 40–41).
Addition produces a pair of positive naturals. Its algebraic laws are stated
using Landau's equivalence relation, before constructing rational numbers.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterII

open ChapterI (Natural)

local infix:50 " ∼ " => definition_8
local infix:50 " >ₑ " => definition_9
local infix:50 " <ₑ " => definition_10
local infix:50 " ≥ₑ " => definition_11

/-- Definition 13, printed p. 26 (PDF 40). -/
def definition_13 (x y : Fraction) : Fraction :=
  (x.1 * y.2 + y.1 * x.2, x.2 * y.2)
abbrev FractionAddition := definition_13

local infixl:65 " +ₑ " => definition_13

/-- Theorem 56: addition respects both equivalence classes. -/
theorem theorem_56 {x y z u : Fraction} (hxy : x ∼ y) (hzu : z ∼ u) :
    (x +ₑ z) ∼ (y +ₑ u) := by
  change x.1 * y.2 = y.1 * x.2 at hxy
  change z.1 * u.2 = u.1 * z.2 at hzu
  have h₁ := congrArg (fun a : Natural => a * (z.2 * u.2)) hxy
  have h₂ := congrArg (fun a : Natural => a * (x.2 * y.2)) hzu
  simp only [ChapterI.natural_eq_iff, ChapterI.mul_val] at h₁ h₂
  change (x.1 * z.2 + z.1 * x.2) * (y.2 * u.2) =
    (y.1 * u.2 + u.1 * y.2) * (x.2 * z.2)
  apply ChapterI.natural_ext
  simp only [ChapterI.mul_val, ChapterI.add_val, Nat.add_mul]
  simp only [Nat.mul_comm, Nat.mul_left_comm] at h₁ h₂ ⊢
  omega
abbrev FractionAdditionRespectsEquivalence := @theorem_56

/-- Theorem 57: the common-denominator rule is an equivalence of pairs. -/
theorem theorem_57 (a b d : Natural) :
    ((a, d) +ₑ (b, d)) ∼ (a + b, d) := by
  apply ChapterI.natural_ext
  simp only [definition_13, ChapterI.mul_val, ChapterI.add_val, Nat.add_mul,
    Nat.mul_assoc]
abbrev AddingFractionsWithCommonDenominator := theorem_57

/-- Theorem 58, printed p. 26 (PDF 40). -/
theorem theorem_58 (x y : Fraction) : (x +ₑ y) ∼ (y +ₑ x) := by
  apply ChapterI.natural_ext
  simp only [definition_13, ChapterI.mul_val, ChapterI.add_val, Nat.add_comm,
    Nat.mul_comm]
abbrev FractionAdditionIsCommutative := theorem_58

/-- Theorem 59, printed p. 27 (PDF 41). -/
theorem theorem_59 (x y z : Fraction) : ((x +ₑ y) +ₑ z) ∼ (x +ₑ (y +ₑ z)) := by
  apply ChapterI.natural_ext
  simp only [definition_13, ChapterI.mul_val, ChapterI.add_val,
    Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.add_assoc, Nat.add_comm]
abbrev FractionAdditionIsAssociative := theorem_59

/-- Theorem 60: adding a positive fraction strictly increases a fraction. -/
theorem theorem_60 (x y : Fraction) : definition_9 (x +ₑ y) x := by
  change x.1 * (x.2 * y.2) < (x.1 * y.2 + y.1 * x.2) * x.2
  have hp := ((y.1 * x.2) * x.2).positive
  simp only [ChapterI.mul_val] at hp
  simp only [ChapterI.lt_iff_val, ChapterI.mul_val, ChapterI.add_val, Nat.add_mul]
  simp only [Nat.mul_comm, Nat.mul_left_comm] at hp ⊢
  omega
abbrev FractionSumExceedsFirstSummand := theorem_60

/-- Theorem 61, printed pp. 27–28 (PDF 41–42). -/
theorem theorem_61 {x y : Fraction} (z : Fraction) (h : x >ₑ y) :
    (x +ₑ z) >ₑ (y +ₑ z) := by
  have hs := (ChapterI.theorem_32 (x.1 * y.2) (y.1 * x.2) (z.2 * z.2)).1 h
  simp only [ChapterI.lt_iff_val, ChapterI.mul_val] at hs
  change (y.1 * z.2 + z.1 * y.2) * (x.2 * z.2) <
    (x.1 * z.2 + z.1 * x.2) * (y.2 * z.2)
  simp only [ChapterI.lt_iff_val, ChapterI.mul_val, ChapterI.add_val, Nat.add_mul]
  simp only [Nat.mul_comm, Nat.mul_left_comm] at hs ⊢
  omega
abbrev FractionAdditionPreservesStrictOrder := @theorem_61

theorem theorem_62 (x y z : Fraction) :
    (x >ₑ y → (x +ₑ z) >ₑ (y +ₑ z)) ∧
    (x ∼ y → (x +ₑ z) ∼ (y +ₑ z)) ∧
    (x <ₑ y → (x +ₑ z) <ₑ (y +ₑ z)) :=
  ⟨theorem_61 z, fun h => theorem_56 h (theorem_37 z),
    fun h => theorem_42 (theorem_61 z (theorem_43 h))⟩
abbrev FractionAdditionPreservesComparison := theorem_62

theorem theorem_63 (x y z : Fraction) :
    ((x +ₑ z) >ₑ (y +ₑ z) → x >ₑ y) ∧
    ((x +ₑ z) ∼ (y +ₑ z) → x ∼ y) ∧
    ((x +ₑ z) <ₑ (y +ₑ z) → x <ₑ y) := by
  have h := theorem_62 x y z
  have hxy := theorem_41 x y
  have hsum := theorem_41 (x +ₑ z) (y +ₑ z)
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
abbrev FractionAdditionReflectsComparison := theorem_63

theorem theorem_64 {x y z u : Fraction} (hxy : x >ₑ y) (hzu : z >ₑ u) :
    (x +ₑ z) >ₑ (y +ₑ u) := by
  have h₁ := theorem_61 z hxy
  have h₂ := theorem_44 (theorem_61 y hzu) (theorem_58 z y) (theorem_58 u y)
  exact theorem_43 (theorem_50 (theorem_42 h₂) (theorem_42 h₁))
abbrev FractionAdditionPreservesTwoStrictInequalities := @theorem_64

theorem theorem_65 {x y z u : Fraction}
    (h : (x ≥ₑ y ∧ z >ₑ u) ∨ (x >ₑ y ∧ z ≥ₑ u)) :
    (x +ₑ z) >ₑ (y +ₑ u) := by
  rcases h with ⟨hxy, hzu⟩ | ⟨hxy, hzu⟩
  · rcases hxy with hxy | hxy
    · exact theorem_64 hxy hzu
    · exact theorem_44 (theorem_61 x hzu) (theorem_58 z x)
        (theorem_39 (theorem_58 u x) (theorem_56 hxy (theorem_37 u)))
  · rcases hzu with hzu | hzu
    · exact theorem_64 hxy hzu
    · exact theorem_44 (theorem_61 z hxy) (theorem_37 _)
        (theorem_56 (theorem_37 y) hzu)
abbrev FractionAdditionPreservesMixedInequalities := @theorem_65

theorem theorem_66 {x y z u : Fraction} (hxy : x ≥ₑ y) (hzu : z ≥ₑ u) :
    (x +ₑ z) ≥ₑ (y +ₑ u) := by
  rcases hxy with hxy | hxy
  · exact Or.inl (theorem_65 (Or.inr ⟨hxy, hzu⟩))
  · rcases hzu with hzu | hzu
    · exact Or.inl (theorem_65 (Or.inl ⟨Or.inr hxy, hzu⟩))
    · exact Or.inr (theorem_56 hxy hzu)
abbrev FractionAdditionPreservesNonStrictOrder := @theorem_66

/-- Definition 14 selects the very pair constructed in Theorem 67, not an
arbitrary representative. The domain proof excludes zero and negative differences.
It is placed before the theorem so that the theorem can verify this construction. -/
def definition_14 (x y : Fraction) (h : x >ₑ y) : Fraction :=
  (⟨(x.1 * y.2).val - (y.1 * x.2).val, by
      have hp := (ChapterI.lt_iff_val (y.1 * x.2) (x.1 * y.2)).mp h
      omega⟩, x.2 * y.2)
abbrev FractionSubtraction := definition_14

/-- The chosen numerator is the positive-natural difference used by Landau. -/
theorem subtraction_numerator (x y : Fraction) (h : x >ₑ y) :
    x.1 * y.2 = y.1 * x.2 + (definition_14 x y h).1 := by
  apply ChapterI.natural_ext
  have hp := (ChapterI.lt_iff_val (y.1 * x.2) (x.1 * y.2)).mp h
  simp only [ChapterI.add_val, definition_14]
  omega

theorem subtraction_solves_addition (x y : Fraction) (h : x >ₑ y) :
    (y +ₑ definition_14 x y h) ∼ x := by
  have hn := subtraction_numerator x y h
  have he := congrArg (fun a : Natural => a * y.2) hn
  simp only [ChapterI.natural_eq_iff, ChapterI.mul_val, ChapterI.add_val,
    Nat.add_mul] at he
  change (y.1 * (x.2 * y.2) + (definition_14 x y h).1 * y.2) * x.2 =
    x.1 * (y.2 * (x.2 * y.2))
  have hnum : y.1 * (x.2 * y.2) + (definition_14 x y h).1 * y.2 =
      (x.1 * y.2) * y.2 := by
    apply ChapterI.natural_ext
    simp only [ChapterI.add_val, ChapterI.mul_val]
    simp only [Nat.mul_comm, Nat.mul_left_comm] at he ⊢
    omega
  rw [hnum]
  apply ChapterI.natural_ext
  simp only [ChapterI.mul_val, Nat.mul_comm, Nat.mul_left_comm]

/-- Theorem 67, printed pp. 29–30 (PDF 43–44). Both existence and
uniqueness up to equivalence are asserted; pair equality would be false. -/
theorem theorem_67 {x y : Fraction} (h : x >ₑ y) :
    (∃ u, (y +ₑ u) ∼ x) ∧
    (∀ v w, (y +ₑ v) ∼ x → (y +ₑ w) ∼ x → v ∼ w) := by
  refine ⟨⟨definition_14 x y h, subtraction_solves_addition x y h⟩, ?_⟩
  intro v w hv hw
  apply (theorem_63 v w y).2.1
  exact theorem_39 (theorem_58 v y)
    (theorem_39 hv (theorem_39 (theorem_38 hw) (theorem_58 y w)))
abbrev FractionSubtractionExistsAndIsUniqueUpToEquivalence := @theorem_67

namespace Section3

/-- The general three-factor rearrangement in Theorem 61's proof,
printed p. 27, PDF 41, lines 73–75. -/
theorem unnumbered_supporting_result_p041_l073_o01 (x y z : Natural) :
    (x * y) * z = (x * z) * y := by
  rw [ChapterI.theorem_31, ChapterI.theorem_29 y z, ← ChapterI.theorem_31]
abbrev ThreeFactorRearrangement := unnumbered_supporting_result_p041_l073_o01

/-- Preliminary remark to Theorem 56, printed p. 26 (PDF 40, line 33). -/
theorem unnumbered_supporting_result_p040_l033_o01 {x y z u : Fraction}
    (hxy : Section1.FractionEquivalenceClass x = Section1.FractionEquivalenceClass y)
    (hzu : Section1.FractionEquivalenceClass z = Section1.FractionEquivalenceClass u) :
    Section1.FractionEquivalenceClass (x +ₑ z) =
      Section1.FractionEquivalenceClass (y +ₑ u) :=
  (Section1.EquivalenceIffSameClass _ _).mp
    (theorem_56 ((Section1.EquivalenceIffSameClass _ _).mpr hxy)
      ((Section1.EquivalenceIffSameClass _ _).mpr hzu))
abbrev SumClassDependsOnlyOnSummandClasses := @unnumbered_supporting_result_p040_l033_o01

/-- Preliminary remark to Theorem 67: positivity prevents a solution when x ≤ y. -/
theorem unnumbered_supporting_result_p043_l070_o01 {x y : Fraction}
    (h : definition_12 x y) : ¬ ∃ u, (y +ₑ u) ∼ x := by
  rintro ⟨u, hu⟩
  have hg := theorem_44 (theorem_60 y u) hu (theorem_37 y)
  have ht := theorem_41 x y
  rcases h with hl | he
  · exact ht.2.2.2 ⟨hg, hl⟩
  · exact ht.2.1 ⟨he, hg⟩
abbrev NonpositiveDifferenceHasNoFractionSolution := @unnumbered_supporting_result_p043_l070_o01

/-- The consequence following Definition 14, printed p. 30 (PDF 44, line 37). -/
theorem unnumbered_supporting_result_p044_l037_o01 {x y v : Fraction}
    (h : x >ₑ y) (hv : x ∼ (y +ₑ v)) : v ∼ definition_14 x y h :=
  (theorem_67 h).2 v (definition_14 x y h) (theorem_38 hv)
    (subtraction_solves_addition x y h)
abbrev AnySubtractionSolutionIsEquivalentToDifference := @unnumbered_supporting_result_p044_l037_o01

end Section3

end Landau.FoundationsOfAnalysis.ChapterII
