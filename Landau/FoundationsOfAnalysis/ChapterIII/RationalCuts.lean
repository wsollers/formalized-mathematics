import Landau.FoundationsOfAnalysis.ChapterIII.Multiplication

/-!
# Rational cuts

Source: SRC-000372, Chapter III §4, printed p. 57 (PDF 71).
The cut R* has precisely the positive rational numbers strictly below R.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterIII

open ChapterII (Rational)
local infix:50 " <ᵣ " => ChapterII.definition_19
local infixl:70 " *ᵣ " => ChapterII.definition_24

theorem theorem_150 (R : Rational) : definition_28 (fun X => X <ᵣ R) := by
  apply (Section1.CutCharacterization _).mpr
  refine ⟨ChapterII.theorem_90 R, ?_, ?_, ?_⟩
  · exact ⟨R, fun h => (ChapterII.theorem_81 R R).2.2.1 ⟨rfl, h⟩⟩
  · intro X Y hXR hYX
    exact ChapterII.theorem_86 hYX hXR
  · intro X hXR
    rcases ChapterII.theorem_91 hXR with ⟨Y, hXY, hYR⟩
    exact ⟨Y, hYR, hXY⟩
abbrev RationalsBelowGivenRationalFormCut := theorem_150

/-- Definition 37: Landau's R*, still distinct from the rational R. -/
def definition_37 (R : Rational) : Cut := ⟨fun X => X <ᵣ R, theorem_150 R⟩
abbrev RationalCut := definition_37

theorem theorem_151 (ξ : Cut) :
    definition_36 ξ (definition_37 (ChapterII.definition_26 1)) = ξ := by
  let one := ChapterII.definition_26 1
  apply Subtype.ext
  funext X
  apply propext
  constructor
  · rintro ⟨Y, Z, hY, hZ, rfl⟩
    have hm := (ChapterII.theorem_105 Z one Y).2.2 hZ
    rw [ChapterII.theorem_102 Z Y, ChapterII.theorem_102 one Y] at hm
    change Y *ᵣ Z <ᵣ Y *ᵣ ChapterII.definition_26 1 at hm
    rw [ChapterII.Section5.RationalMultiplicationByOne] at hm
    exact theorem_120 ξ hY hm
  · intro hX
    rcases ((Section1.CutCharacterization _).mp ξ.property).2.2.2 X hX with ⟨Y, hY, hXY⟩
    let Z := ChapterII.definition_27 X Y
    have he : Y *ᵣ Z = X := (ChapterII.rational_division_spec X Y).1
    have hZ : Z <ᵣ one := by
      apply (ChapterII.theorem_106 Z one Y).2.2
      rw [ChapterII.theorem_102 Z Y, he, ChapterII.theorem_102 one Y]
      exact (ChapterII.Section5.RationalMultiplicationByOne Y).symm ▸ hXY
    exact ⟨Y, Z, hY, hZ, he.symm⟩
abbrev CutMultiplicationByRationalOne := theorem_151

end Landau.FoundationsOfAnalysis.ChapterIII
