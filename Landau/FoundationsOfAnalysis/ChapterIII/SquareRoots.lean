import Landau.FoundationsOfAnalysis.ChapterIII.Membership

/-!
# Square roots of positive cuts

Source: SRC-000372, Chapter III §5, printed pp. 65–67 (PDF 79–81).
The construction uses the positive rationals whose squares are lower numbers.
All square-root claims concern positive cuts, so no zero or signed case is lost.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterIII

open ChapterII (Rational)
local infix:50 " <ᵣ " => ChapterII.definition_19
local infix:50 " >ᵣ " => ChapterII.definition_18
local infixl:65 " +ᵣ " => ChapterII.definition_22
local infixl:70 " *ᵣ " => ChapterII.definition_24
local infix:50 " <𝚌 " => definition_31
local infix:50 " >𝚌 " => definition_30
local infixl:70 " *𝚌 " => definition_36

theorem rational_common_lower (A B : Rational) : ∃ D, D <ᵣ A ∧ D <ᵣ B := by
  rcases (ChapterII.theorem_81 A B).1 with he | hg | hl
  · rcases ChapterII.theorem_90 A with ⟨D, hD⟩
    exact ⟨D, hD, he ▸ hD⟩
  · rcases ChapterII.theorem_90 B with ⟨D, hD⟩
    exact ⟨D, ChapterII.theorem_86 hD (ChapterII.theorem_82 hg), hD⟩
  · rcases ChapterII.theorem_90 A with ⟨D, hD⟩
    exact ⟨D, hD, ChapterII.theorem_86 hD hl⟩

theorem rational_square_expansion (X D : Rational) :
    (X +ᵣ D) *ᵣ (X +ᵣ D) = (X *ᵣ X) +ᵣ ((X +ᵣ (X +ᵣ D)) *ᵣ D) := by
  rw [ChapterII.theorem_104 (X +ᵣ D) X D,
    ChapterII.theorem_102 (X +ᵣ D) X, ChapterII.theorem_104 X X D,
    ChapterII.theorem_93, ChapterII.theorem_102 X D,
    ChapterII.theorem_102 (X +ᵣ D) D, ← ChapterII.theorem_104 D X (X +ᵣ D),
    ChapterII.theorem_102 D (X +ᵣ (X +ᵣ D))]

/-- A positive rational square strictly below a bound can be enlarged while
remaining below it. The increment is bounded by 1 and the scaled difference. -/
theorem rational_square_can_increase (X R : Rational) (h : X *ᵣ X <ᵣ R) :
    ∃ Y, X <ᵣ Y ∧ Y *ᵣ Y <ᵣ R := by
  let one := ChapterII.definition_26 1
  let A := ChapterII.definition_23 R (X *ᵣ X) (ChapterII.theorem_83 h)
  let C := X +ᵣ (X +ᵣ one)
  let q := ChapterII.definition_27 A C
  have hA : (X *ᵣ X) +ᵣ A = R :=
    (ChapterII.rational_subtraction_spec R (X *ᵣ X) (ChapterII.theorem_83 h)).1
  have hq : C *ᵣ q = A := (ChapterII.rational_division_spec A C).1
  rcases rational_common_lower one q with ⟨D, hD1, hDq⟩
  have hXD : X +ᵣ D <ᵣ X +ᵣ one := by
    rw [ChapterII.theorem_92 X D, ChapterII.theorem_92 X one]
    exact (ChapterII.theorem_96 D one X).2.2 hD1
  have hC : X +ᵣ (X +ᵣ D) <ᵣ C := by
    change X +ᵣ (X +ᵣ D) <ᵣ X +ᵣ (X +ᵣ one)
    rw [ChapterII.theorem_92 X (X +ᵣ D), ChapterII.theorem_92 X (X +ᵣ one)]
    exact (ChapterII.theorem_96 (X +ᵣ D) (X +ᵣ one) X).2.2 hXD
  have hDA : C *ᵣ D <ᵣ A := by
    have hm := (ChapterII.theorem_105 D q C).2.2 hDq
    rw [ChapterII.theorem_102 D C, ChapterII.theorem_102 q C, hq] at hm
    exact hm
  have hsmall := ChapterII.theorem_86
    ((ChapterII.theorem_105 (X +ᵣ (X +ᵣ D)) C D).2.2 hC) hDA
  refine ⟨X +ᵣ D, ChapterII.theorem_82 (ChapterII.theorem_94 X D), ?_⟩
  rw [rational_square_expansion, ← hA,
    ChapterII.theorem_92 (X *ᵣ X) ((X +ᵣ (X +ᵣ D)) *ᵣ D),
    ChapterII.theorem_92 (X *ᵣ X) A]
  exact (ChapterII.theorem_96 _ _ (X *ᵣ X)).2.2 hsmall

def squareRootLowerClass (ζ : Cut) (X : Rational) : Prop := ζ.val (X *ᵣ X)

theorem squareRoot_class_is_cut (ζ : Cut) : definition_28 (squareRootLowerClass ζ) := by
  apply (Section1.CutCharacterization _).mpr
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases ζ.property.1 with ⟨R, hR⟩
    rcases rational_common_lower R (ChapterII.definition_26 1) with ⟨X, hXR, hX1⟩
    have hm := (ChapterII.theorem_105 X (ChapterII.definition_26 1) X).2.2 hX1
    rw [ChapterII.theorem_102 (ChapterII.definition_26 1) X,
      ChapterII.Section5.RationalMultiplicationByOne] at hm
    exact ⟨X, theorem_120 ζ hR (ChapterII.theorem_86 hm hXR)⟩
  · rcases ζ.property.2.1 with ⟨U, hU⟩
    let T := U +ᵣ ChapterII.definition_26 1
    have hTU : T >ᵣ U := ChapterII.theorem_94 U _
    have hT1 : T >ᵣ ChapterII.definition_26 1 := by
      change (U +ᵣ ChapterII.definition_26 1) >ᵣ ChapterII.definition_26 1
      rw [ChapterII.theorem_92 U (ChapterII.definition_26 1)]
      exact ChapterII.theorem_94 _ _
    have hm := (ChapterII.theorem_105 T (ChapterII.definition_26 1) T).1 hT1
    rw [ChapterII.theorem_102 (ChapterII.definition_26 1) T,
      ChapterII.Section5.RationalMultiplicationByOne] at hm
    exact ⟨T, theorem_119 ζ (theorem_119 ζ hU hTU) hm⟩
  · intro X Y hX hYX
    exact theorem_120 ζ hX (ChapterII.theorem_82
      (ChapterII.theorem_107 X Y X Y (ChapterII.theorem_83 hYX) (ChapterII.theorem_83 hYX)))
  · intro X hX
    rcases ((Section1.CutCharacterization _).mp ζ.property).2.2.2 (X *ᵣ X) hX with ⟨R, hR, hXR⟩
    rcases rational_square_can_increase X R hXR with ⟨Y, hXY, hYYR⟩
    exact ⟨Y, theorem_120 ζ hR hYYR, hXY⟩

def squareRootCut (ζ : Cut) : Cut := ⟨squareRootLowerClass ζ, squareRoot_class_is_cut ζ⟩

theorem squareRootCut_square (ζ : Cut) : (squareRootCut ζ *𝚌 squareRootCut ζ) = ζ := by
  apply Subtype.ext
  funext Z
  apply propext
  constructor
  · rintro ⟨X, Y, hX, hY, rfl⟩
    rcases (ChapterII.theorem_81 X Y).1 with he | hg | hl
    · exact he ▸ hX
    · have hm := (ChapterII.theorem_105 Y X X).2.2 (ChapterII.theorem_82 hg)
      rw [ChapterII.theorem_102 Y X] at hm
      exact theorem_120 ζ hX hm
    · exact theorem_120 ζ hY ((ChapterII.theorem_105 X Y Y).2.2 hl)
  · intro hζZ
    classical
    by_cases hZ : (squareRootCut ζ *𝚌 squareRootCut ζ).val Z
    · exact hZ
    · rcases ((Section1.CutCharacterization _).mp ζ.property).2.2.2 Z hζZ with ⟨W, hζW, hZW⟩
      have hW : definition_41 W >𝚌 (squareRootCut ζ *𝚌 squareRootCut ζ) := ⟨Z, hZW, hZ⟩
      rcases theorem_160 (squareRootCut ζ) (squareRootCut ζ) W hW with ⟨X, Y, he, hX, hY⟩
      have upperX := (theorem_158 (squareRootCut ζ) X).2.mpr hX
      have upperY := (theorem_158 (squareRootCut ζ) Y).2.mpr hY
      rw [he] at hζW
      apply False.elim
      rcases (ChapterII.theorem_81 X Y).1 with heq | hg | hl
      · subst Y
        exact upperX hζW
      · exact upperY (theorem_120 ζ hζW
          ((ChapterII.theorem_105 Y X Y).2.2 (ChapterII.theorem_82 hg)))
      · have hm := (ChapterII.theorem_105 X Y X).2.2 hl
        rw [ChapterII.theorem_102 Y X] at hm
        exact upperX (theorem_120 ζ hζW hm)

/-- Theorem 161: every positive cut has exactly one positive square root. -/
theorem theorem_161 (ζ : Cut) : UniqueExists (fun ξ => (ξ *𝚌 ξ) = ζ) := by
  refine ⟨squareRootCut ζ, squareRootCut_square ζ, ?_⟩
  intro ξ hξ
  rcases (theorem_123 ξ (squareRootCut ζ)).1 with he | hg | hl
  · exact he
  · have hs := theorem_147 hg hg
    rw [hξ, squareRootCut_square] at hs
    exact False.elim ((theorem_123 ζ ζ).2.1 ⟨rfl, hs⟩)
  · have hs := theorem_147 (theorem_122 hl) (theorem_122 hl)
    rw [hξ, squareRootCut_square] at hs
    exact False.elim ((theorem_123 ζ ζ).2.1 ⟨rfl, hs⟩)
abbrev PositiveCutHasUniqueSquareRoot := theorem_161

namespace Section5

/-- The construction assertion in part II of Theorem 161's proof (PDF 79,
line 64), expressed in the book's rational-as-cut notation. -/
theorem unnumbered_supporting_result_p079_l064_o01 (ζ : Cut) :
    definition_28 (fun X => definition_41 (X *ᵣ X) <𝚌 ζ) := by
  have he : (fun X => definition_41 (X *ᵣ X) <𝚌 ζ) = squareRootLowerClass ζ :=
    funext fun X => propext (theorem_158 ζ (X *ᵣ X)).1.symm
  rw [he]
  exact squareRoot_class_is_cut ζ
abbrev RationalsWhoseSquaresAreBelowCutFormCut := unnumbered_supporting_result_p079_l064_o01

end Section5

end Landau.FoundationsOfAnalysis.ChapterIII
