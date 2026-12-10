import Landau.FoundationsOfAnalysis.ChapterI.Unnumbered

/-!
# Fractions and equivalence

Source: SRC-000372, Chapter II §1, printed pp. 19–20 (PDF 33–34).
Fractions are ordered pairs, not rational numbers. Equivalent pairs need not be
identical. Their classes are represented here as membership predicates; the
later rational-number construction will use those classes.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterII

open ChapterI (Natural)

/-- Definition 7: an ordered pair of positive natural numbers. -/
def definition_7 := Natural × Natural
abbrev Fraction := definition_7

/-- Definition 8: equality of cross products. -/
def definition_8 (x y : Fraction) : Prop := x.1 * y.2 = y.1 * x.2
abbrev FractionEquivalence := definition_8

local infix:50 " ∼ " => definition_8

/-- Theorem 37, printed p. 19 (PDF 33). -/
theorem theorem_37 (x : Fraction) : x ∼ x := rfl
abbrev FractionEquivalenceIsReflexive := theorem_37

/-- Theorem 38, printed p. 19 (PDF 33). -/
theorem theorem_38 {x y : Fraction} (h : x ∼ y) : y ∼ x := h.symm
abbrev FractionEquivalenceIsSymmetric := @theorem_38

namespace Section1

/-- The unnumbered rearrangement in the proof of Theorem 39 (PDF 34, lines 7–12). -/
theorem unnumbered_supporting_result_p034_l007_o01 (x y z u : Natural) :
    (x * y) * (z * u) = (x * u) * (z * y) := by
  apply ChapterI.natural_ext
  simp only [ChapterI.mul_val, Nat.mul_comm, Nat.mul_left_comm]
abbrev FourFactorRearrangement := unnumbered_supporting_result_p034_l007_o01

end Section1

/-- Theorem 39. The common positive factor can be cancelled by Theorem 33. -/
theorem theorem_39 {x y z : Fraction} (hxy : x ∼ y) (hyz : y ∼ z) : x ∼ z := by
  change x.1 * y.2 = y.1 * x.2 at hxy
  change y.1 * z.2 = z.1 * y.2 at hyz
  change x.1 * z.2 = z.1 * x.2
  apply (ChapterI.theorem_33 _ _ (y.1 * y.2)).2.1
  calc
    (x.1 * z.2) * (y.1 * y.2) = (x.1 * y.2) * (y.1 * z.2) :=
      Section1.FourFactorRearrangement _ _ _ _
    _ = (y.1 * x.2) * (z.1 * y.2) := by rw [hxy, hyz]
    _ = (z.1 * x.2) * (y.1 * y.2) := by
      apply ChapterI.natural_ext
      simp only [ChapterI.mul_val, Nat.mul_comm, Nat.mul_left_comm]
abbrev FractionEquivalenceIsTransitive := @theorem_39

namespace Section1

/-- The class of all fractions equivalent to the given fraction (PDF 34, line 25). -/
def unnumbered_definition_p034_l025_o01 (x : Fraction) : Fraction → Prop :=
  fun y => y ∼ x
abbrev FractionEquivalenceClass := unnumbered_definition_p034_l025_o01

/-- The unnumbered class characterization following Theorem 39. -/
theorem unnumbered_supporting_result_p034_l025_o01 (x y : Fraction) :
    x ∼ y ↔ FractionEquivalenceClass x = FractionEquivalenceClass y := by
  constructor
  · intro h
    funext z
    apply propext
    exact ⟨fun hz => theorem_39 hz h, fun hz => theorem_39 hz (theorem_38 h)⟩
  · intro h
    have hx : FractionEquivalenceClass x x := theorem_37 x
    rw [h] at hx
    exact hx
abbrev EquivalenceIffSameClass := unnumbered_supporting_result_p034_l025_o01

end Section1

/-- Theorem 40, printed p. 20 (PDF 34). The scale factor is positive. -/
theorem theorem_40 (x : Fraction) (scale : Natural) :
    x ∼ (x.1 * scale, x.2 * scale) := by
  change x.1 * (x.2 * scale) = (x.1 * scale) * x.2
  apply ChapterI.natural_ext
  simp only [ChapterI.mul_val, Nat.mul_comm, Nat.mul_left_comm]
abbrev ScalingNumeratorAndDenominatorPreservesEquivalence := theorem_40

end Landau.FoundationsOfAnalysis.ChapterII
