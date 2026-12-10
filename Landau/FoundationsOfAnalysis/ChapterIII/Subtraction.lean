import Landau.FoundationsOfAnalysis.ChapterIII.Addition

/-!
# Subtraction of cuts

Source: SRC-000372, Chapter III §3, printed pp. 51–53 (PDF 65–67).
The difference class is expressed additively: D belongs when Y + D is lower
for the first cut and Y is upper for the second. The equivalence with Landau's
set of positive differences X - Y is proved explicitly below.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterIII

open ChapterII (Rational)
local infix:50 " <ᵣ " => ChapterII.definition_19
local infix:50 " >ᵣ " => ChapterII.definition_18
local infixl:65 " +ᵣ " => ChapterII.definition_22
local infixl:65 " +𝚌 " => definition_34

def differenceLowerClass (ξ η : Cut) (D : Rational) : Prop :=
  ∃ Y, ¬ η.val Y ∧ ξ.val (Y +ᵣ D)

/-- The additive description is precisely the source's positive differences. -/
theorem differenceLowerClass_iff (ξ η : Cut) (D : Rational) :
    differenceLowerClass ξ η D ↔
      ∃ X Y, ξ.val X ∧ ¬ η.val Y ∧
        ∃ h : X >ᵣ Y, D = ChapterII.definition_23 X Y h := by
  constructor
  · rintro ⟨Y, hY, hX⟩
    have h := ChapterII.theorem_94 Y D
    exact ⟨Y +ᵣ D, Y, hX, hY, h,
      (ChapterII.rational_subtraction_spec (Y +ᵣ D) Y h).2 D rfl⟩
  · rintro ⟨X, Y, hX, hY, h, rfl⟩
    exact ⟨Y, hY, (ChapterII.rational_subtraction_spec X Y h).1.symm ▸ hX⟩

theorem difference_class_is_cut {ξ η : Cut} (h : definition_30 ξ η) :
    definition_28 (differenceLowerClass ξ η) := by
  apply (Section1.CutCharacterization _).mpr
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases h with ⟨Y, hξY, hηY⟩
    rcases ((Section1.CutCharacterization _).mp ξ.property).2.2.2 Y hξY with ⟨X, hX, hYX⟩
    have hgt := ChapterII.theorem_83 hYX
    exact ⟨ChapterII.definition_23 X Y hgt,
      (differenceLowerClass_iff ξ η _).mpr ⟨X, Y, hX, hηY, hgt, rfl⟩⟩
  · rcases ξ.property.2.1 with ⟨U, hU⟩
    refine ⟨U, ?_⟩
    rintro ⟨Y, _, hYU⟩
    have hlt : U <ᵣ Y +ᵣ U := by
      rw [ChapterII.theorem_92 Y U]
      exact ChapterII.theorem_82 (ChapterII.theorem_94 U Y)
    exact hU (theorem_120 ξ hYU hlt)
  · rintro D E ⟨Y, hY, hYD⟩ hED
    refine ⟨Y, hY, theorem_120 ξ hYD ?_⟩
    rw [ChapterII.theorem_92 Y E, ChapterII.theorem_92 Y D]
    exact (ChapterII.theorem_96 E D Y).2.2 hED
  · rintro D ⟨Y, hY, hYD⟩
    rcases ((Section1.CutCharacterization _).mp ξ.property).2.2.2 (Y +ᵣ D) hYD with
      ⟨X, hX, hlt⟩
    have hYX : X >ᵣ Y := ChapterII.theorem_83
      (ChapterII.theorem_86 (ChapterII.theorem_82 (ChapterII.theorem_94 Y D)) hlt)
    let E := ChapterII.definition_23 X Y hYX
    have he : Y +ᵣ E = X := (ChapterII.rational_subtraction_spec X Y hYX).1
    refine ⟨E, ⟨Y, hY, he.symm ▸ hX⟩, ?_⟩
    apply (ChapterII.theorem_97 D E Y).2.2
    rw [ChapterII.theorem_92 D Y, ChapterII.theorem_92 E Y, he]
    exact hlt

def differenceCut (ξ η : Cut) (h : definition_30 ξ η) : Cut :=
  ⟨differenceLowerClass ξ η, difference_class_is_cut h⟩

theorem differenceCut_solves_addition {ξ η : Cut} (h : definition_30 ξ η) :
    (η +𝚌 differenceCut ξ η h) = ξ := by
  let ν := differenceCut ξ η h
  have special (Z : Rational) (hξZ : ξ.val Z) (hηZ : ¬ η.val Z) :
      (η +𝚌 ν).val Z := by
    rcases ((Section1.CutCharacterization _).mp ξ.property).2.2.2 Z hξZ with ⟨X, hX, hZX⟩
    have hXZ := ChapterII.theorem_83 hZX
    let A := ChapterII.definition_23 X Z hXZ
    have hZA : Z +ᵣ A = X := (ChapterII.rational_subtraction_spec X Z hXZ).1
    rcases cut_gap_exists η A with ⟨Y, hηY, hηYA⟩
    have hZY := ChapterII.theorem_83 (η.property.2.2.1 Y Z hηY hηZ)
    let D := ChapterII.definition_23 Z Y hZY
    have hYD : Y +ᵣ D = Z := (ChapterII.rational_subtraction_spec Z Y hZY).1
    have he : (Y +ᵣ A) +ᵣ D = X := by
      rw [ChapterII.theorem_93 Y A D, ChapterII.theorem_92 A D,
        ← ChapterII.theorem_93 Y D A, hYD, hZA]
    exact ⟨Y, D, hηY, ⟨Y +ᵣ A, hηYA, he.symm ▸ hX⟩, hYD.symm⟩
  apply Subtype.ext
  funext Z
  apply propext
  constructor
  · rintro ⟨Y, D, hηY, ⟨U, hηU, hξUD⟩, rfl⟩
    exact theorem_120 ξ hξUD ((ChapterII.theorem_96 Y U D).2.2
      (η.property.2.2.1 Y U hηY hηU))
  · intro hξZ
    classical
    by_cases hηZ : η.val Z
    · rcases h with ⟨W, hξW, hηW⟩
      exact theorem_120 (η +𝚌 ν) (special W hξW hηW)
        (η.property.2.2.1 Z W hηZ hηW)
    · exact special Z hξZ hηZ

/-- Theorem 140, including both existence and uniqueness. -/
theorem theorem_140 {ξ η : Cut} (h : definition_30 ξ η) :
    UniqueExists (fun υ => (η +𝚌 υ) = ξ) := by
  refine ⟨differenceCut ξ η h, differenceCut_solves_addition h, ?_⟩
  intro υ hυ
  apply (theorem_136 υ (differenceCut ξ η h) η).2.1
  rw [theorem_130 υ η, theorem_130 (differenceCut ξ η h) η,
    hυ, differenceCut_solves_addition h]
abbrev CutSubtractionExistsAndIsUnique := @theorem_140

/-- Definition 35 names the unique solution, represented by the explicit cut. -/
def definition_35 (ξ η : Cut) (h : definition_30 ξ η) : Cut := differenceCut ξ η h
abbrev CutSubtraction := definition_35

theorem cut_subtraction_spec (ξ η : Cut) (h : definition_30 ξ η) :
    (η +𝚌 definition_35 ξ η h) = ξ ∧
    ∀ υ, (η +𝚌 υ) = ξ → υ = definition_35 ξ η h := by
  refine ⟨differenceCut_solves_addition h, ?_⟩
  intro υ hυ
  apply (theorem_136 υ (definition_35 ξ η h) η).2.1
  rw [theorem_130 υ η, theorem_130 (definition_35 ξ η h) η,
    hυ, show (η +𝚌 definition_35 ξ η h) = ξ from differenceCut_solves_addition h]

namespace Section3

/-- Preliminary remark to Theorem 140: positive-cut subtraction needs ξ > η. -/
theorem unnumbered_supporting_result_p066_l010_o01 {ξ η : Cut}
    (h : definition_33 ξ η) : ¬ ∃ υ, (η +𝚌 υ) = ξ := by
  rintro ⟨υ, he⟩
  have hg := theorem_133 η υ
  rw [he] at hg
  rcases h with hl | heq
  · exact (theorem_123 ξ η).2.2.2 ⟨hg, hl⟩
  · exact (theorem_123 ξ η).2.1 ⟨heq, hg⟩
abbrev NonpositiveCutDifferenceHasNoSolution := @unnumbered_supporting_result_p066_l010_o01

/-- The construction assertion in part II of the proof (PDF 66, line 22),
stated directly as the set of positive differences used in the book. -/
theorem unnumbered_supporting_result_p066_l022_o01 {ξ η : Cut}
    (h : definition_30 ξ η) :
    definition_28 (fun D => ∃ X Y, ξ.val X ∧ ¬ η.val Y ∧
      ∃ hXY : X >ᵣ Y, D = ChapterII.definition_23 X Y hXY) := by
  have he : (fun D => ∃ X Y, ξ.val X ∧ ¬ η.val Y ∧
      ∃ hXY : X >ᵣ Y, D = ChapterII.definition_23 X Y hXY) = differenceLowerClass ξ η :=
    funext fun D => propext (differenceLowerClass_iff ξ η D).symm
  rw [he]
  exact difference_class_is_cut h
abbrev PositiveDifferencesFormCut := @unnumbered_supporting_result_p066_l022_o01

end Section3

end Landau.FoundationsOfAnalysis.ChapterIII
