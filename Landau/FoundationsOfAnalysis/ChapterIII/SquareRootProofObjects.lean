import Landau.FoundationsOfAnalysis.ChapterIII.SquareRoots
import Landau.FoundationsOfAnalysis.ChapterIII.MultiplicativeProofObjects

/-!
# Named constructions in the last cut proofs

SRC-000372, Chapter III §5, printed pp. 65–68 (PDF 79–82).
The rational numbers in these formulas are embedded explicitly when compared
with cuts. The positive differences in the irrationality argument are represented
in Chapter I's positive integers, via the established integer correspondences.
Theorem 162 uses an alternative parity descent; the source's named differences
and its general square identity are recorded here without assuming irrationality.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterIII.Section5

open ChapterII (Rational)
local infix:50 " ≤𝚌 " => definition_33
local infixl:65 " +𝚌 " => definition_34
local infixl:70 " *𝚌 " => definition_36

/-- The smaller of 1 and (Z−ξη)/((ξ+η)+1), in Theorem 160. -/
noncomputable def unnumbered_definition_p079_l019_o01 (ξ η : Cut) (Z : Rational)
    (h : definition_30 (definition_41 Z) (ξ *𝚌 η)) : Cut := by
  classical
  let one := definition_41 (ChapterII.definition_26 1)
  let q := definition_38 (definition_35 (definition_41 Z) (ξ *𝚌 η) h) ((ξ +𝚌 η) +𝚌 one)
  exact if one ≤𝚌 q then one else q
noncomputable abbrev UpperProductFactorMargin := unnumbered_definition_p079_l019_o01

/-- Both bounds stated immediately after the margin's definition. -/
theorem unnumbered_supporting_result_p079_l020_o01 (ξ η : Cut) (Z : Rational)
    (h : definition_30 (definition_41 Z) (ξ *𝚌 η)) :
    UpperProductFactorMargin ξ η Z h ≤𝚌 definition_41 (ChapterII.definition_26 1) ∧
    UpperProductFactorMargin ξ η Z h ≤𝚌
      definition_38 (definition_35 (definition_41 Z) (ξ *𝚌 η) h)
        ((ξ +𝚌 η) +𝚌 definition_41 (ChapterII.definition_26 1)) := by
  classical
  unfold UpperProductFactorMargin unnumbered_definition_p079_l019_o01
  dsimp only
  split
  · rename_i hle
    exact ⟨Or.inr rfl, hle⟩
  · rename_i hnot
    rcases (theorem_123 (definition_41 (ChapterII.definition_26 1))
      (definition_38 (definition_35 (definition_41 Z) (ξ *𝚌 η) h)
        ((ξ +𝚌 η) +𝚌 definition_41 (ChapterII.definition_26 1)))).1 with he | hg | hl
    · exact False.elim (hnot (Or.inr he))
    · exact ⟨Or.inl (theorem_121 hg), Or.inr rfl⟩
    · exact False.elim (hnot (Or.inl hl))
abbrev UpperProductFactorMarginBounds := unnumbered_supporting_result_p079_l020_o01

/-- The first rational factor X=Z/Z₂. -/
noncomputable def unnumbered_definition_p079_l045_o01 (Z Z₂ : Rational) : Rational :=
  ChapterII.definition_27 Z Z₂
noncomputable abbrev UpperProductFirstFactor := unnumbered_definition_p079_l045_o01

/-- The second factor Y=Z₂ is the chosen rational upper approximation. -/
def unnumbered_definition_p079_l047_o01 (Z₂ : Rational) : Rational := Z₂
abbrev UpperProductSecondFactor := unnumbered_definition_p079_l047_o01

/-- The literal rational-as-cut description of the square-root lower class. -/
def unnumbered_definition_p079_l064_o01 (ζ : Cut) (X : Rational) : Prop :=
  definition_31 (definition_41 (ChapterII.definition_24 X X)) ζ
abbrev SquareRootConstructionLowerClass := unnumbered_definition_p079_l064_o01

/-- The cut named ξ after the construction, using the literal source predicate. -/
def unnumbered_definition_p080_l050_o01 (ζ : Cut) : Cut :=
  ⟨SquareRootConstructionLowerClass ζ, RationalsWhoseSquaresAreBelowCutFormCut ζ⟩
abbrev ConstructedSquareRootCut := unnumbered_definition_p080_l050_o01

/-- The assertion about this exact constructed cut, rather than a chosen root. -/
theorem unnumbered_supporting_result_p080_l052_o01 (ζ : Cut) :
    ConstructedSquareRootCut ζ *𝚌 ConstructedSquareRootCut ζ = ζ := by
  have he : ConstructedSquareRootCut ζ = squareRootCut ζ := by
    apply Subtype.ext
    funext X
    exact propext (theorem_158 ζ (ChapterII.definition_24 X X)).1.symm
  rw [he]
  exact squareRootCut_square ζ
abbrev ConstructedSquareRootSquaresToOriginal := unnumbered_supporting_result_p080_l052_o01

/-- The greater of X₁ and X₂ in the first contradiction. -/
noncomputable def unnumbered_definition_p080_l064_o01 (X₁ X₂ : Rational) : Rational :=
  Section4.DistributivityCommonLowerNumber X₁ X₂
noncomputable abbrev SquareRootLowerFactorMaximum := unnumbered_definition_p080_l064_o01

/-- The lesser of X₁ and X₂ in the second contradiction. -/
noncomputable def unnumbered_definition_p081_l016_o01 (X₁ X₂ : Rational) : Rational := by
  classical
  exact if ChapterII.definition_21 X₁ X₂ then X₁ else X₂
noncomputable abbrev SquareRootUpperFactorMinimum := unnumbered_definition_p081_l016_o01

/-- u=x−y; strict positivity is essential to Landau's integer domain. -/
def unnumbered_definition_p081_l052_o01 (x y : ChapterI.Natural) (h : y < x) :
    ChapterI.Natural :=
  ⟨x.val - y.val, by have hv := (ChapterI.lt_iff_val y x).mp h; omega⟩
abbrev IrrationalDescentDenominator := unnumbered_definition_p081_l052_o01

/-- The binomial identity stated for arbitrary positive integers v and w. -/
theorem unnumbered_supporting_result_p081_l060_o01 (v w : ChapterI.Natural) :
    (v + w) * (v + w) = (v * v + ChapterI.successor 1 * (v * w)) + w * w := by
  apply ChapterI.natural_ext
  simp only [ChapterI.mul_val, ChapterI.add_val, ChapterI.successor_val, ChapterI.one_val,
    Nat.add_mul, Nat.mul_add, Nat.mul_comm w.val v.val]
  omega
abbrev PositiveIntegerBinomialSquare := unnumbered_supporting_result_p081_l060_o01

/-- t=y−u, again retaining the strict positive-difference domain. -/
def unnumbered_definition_p082_l007_o01 (y u : ChapterI.Natural) (h : u < y) :
    ChapterI.Natural :=
  ⟨y.val - u.val, by have hv := (ChapterI.lt_iff_val u y).mp h; omega⟩
abbrev IrrationalDescentNumerator := unnumbered_definition_p082_l007_o01

end Landau.FoundationsOfAnalysis.ChapterIII.Section5
