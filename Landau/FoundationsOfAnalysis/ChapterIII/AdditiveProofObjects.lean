import Landau.FoundationsOfAnalysis.ChapterIII.Subtraction

/-!
# Auxiliary constructions in the cut-addition proofs

SRC-000372, printed pp. 49–52 (PDF 63–66). Theorem 132 is already
proved without selecting a least crossing index. Here we also formalize
Landau's particular least-index construction, including its two endpoint cases.
Positive natural indices represent the positive integer classes via Definition 26.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterIII.Section3

open ChapterII (Rational)
open ChapterI (Natural)
local infixl:65 " +ᵣ " => ChapterII.definition_22
local infixl:70 " *ᵣ " => ChapterII.definition_24

/-- The arithmetic progression in Theorem 132, PDF 63, line 48. -/
def unnumbered_definition_p063_l048_o01 (X₁ A : Rational) (n : Natural) : Rational :=
  X₁ +ᵣ (ChapterII.definition_26 n *ᵣ A)
abbrev CutGapProgression := unnumbered_definition_p063_l048_o01

/-- The set of indices whose progression values are upper numbers, PDF 64, line 7. -/
def unnumbered_definition_p064_l007_o01 (ξ : Cut) (X₁ A : Rational) (n : Natural) : Prop :=
  ¬ ξ.val (CutGapProgression X₁ A n)
abbrev UpperCrossingIndices := unnumbered_definition_p064_l007_o01

/-- The progression has an upper number, PDF 63, lines 49–58. -/
theorem unnumbered_supporting_result_p063_l049_o01 (ξ : Cut) (X₁ A : Rational) :
    ∃ n, UpperCrossingIndices ξ X₁ A n := by
  obtain ⟨U, hU⟩ := ξ.property.2.1
  obtain ⟨n, hn⟩ := ChapterII.theorem_115 A U
  refine ⟨n, theorem_119 ξ hU ?_⟩
  apply ChapterII.theorem_83
  apply ChapterII.theorem_86 (ChapterII.theorem_82 hn)
  change ChapterII.definition_19 (ChapterII.definition_26 n *ᵣ A)
    (X₁ +ᵣ (ChapterII.definition_26 n *ᵣ A))
  rw [ChapterII.theorem_92 X₁]
  exact ChapterII.theorem_82 (ChapterII.theorem_94 _ _)
abbrev ProgressionReachesUpperClass := unnumbered_supporting_result_p063_l049_o01

/-- The least positive integer u selected in the proof, PDF 64, line 9. -/
noncomputable def unnumbered_definition_p064_l009_o01
    (ξ : Cut) (X₁ A : Rational) : Natural :=
  Classical.choose (ChapterI.theorem_27 (UpperCrossingIndices ξ X₁ A)
    (ProgressionReachesUpperClass ξ X₁ A))
noncomputable abbrev LeastUpperCrossingIndex := unnumbered_definition_p064_l009_o01

/-- Minimality asserted at the start of PDF 64. -/
theorem unnumbered_supporting_result_p064_l007_o01 (ξ : Cut) (X₁ A : Rational) :
    UpperCrossingIndices ξ X₁ A (LeastUpperCrossingIndex ξ X₁ A) ∧
      ∀ n, UpperCrossingIndices ξ X₁ A n →
        n ≠ LeastUpperCrossingIndex ξ X₁ A → LeastUpperCrossingIndex ξ X₁ A < n :=
  Classical.choose_spec (ChapterI.theorem_27 (UpperCrossingIndices ξ X₁ A)
    (ProgressionReachesUpperClass ξ X₁ A))
abbrev LeastUpperCrossingIndexIsLeast := unnumbered_supporting_result_p064_l007_o01

/-- X is X₁ when u=1, and X₁+(u−1)A otherwise (PDF 64, lines 15–20).
The predecessor is selected only in the non-one branch, so zero is never an index. -/
noncomputable def unnumbered_definition_p064_l015_o01
    (X₁ A : Rational) (u : Natural) : Rational :=
  if h : u = 1 then X₁
  else CutGapProgression X₁ A (Classical.choose (ChapterI.theorem_3 u h))
noncomputable abbrev CutGapLowerEndpoint := unnumbered_definition_p064_l015_o01

/-- U is X₁+uA in both cases (PDF 64, lines 15–20). -/
def unnumbered_definition_p064_l015_o02 (X₁ A : Rational) (u : Natural) : Rational :=
  CutGapProgression X₁ A u
abbrev CutGapUpperEndpoint := unnumbered_definition_p064_l015_o02

/-- The endpoint construction has exactly the requested gap, PDF 64, line 21. -/
theorem unnumbered_supporting_result_p064_l021_o01
    (ξ : Cut) (X₁ A : Rational) (hX₁ : ξ.val X₁) :
    let u := LeastUpperCrossingIndex ξ X₁ A
    let X := CutGapLowerEndpoint X₁ A u
    let U := CutGapUpperEndpoint X₁ A u
    ξ.val X ∧ ¬ ξ.val U ∧ ∃ h : ChapterII.definition_18 U X,
      ChapterII.definition_23 U X h = A := by
  classical
  dsimp only
  let u := LeastUpperCrossingIndex ξ X₁ A
  have hu := LeastUpperCrossingIndexIsLeast ξ X₁ A
  have lower : ξ.val (CutGapLowerEndpoint X₁ A u) := by
    unfold CutGapLowerEndpoint unnumbered_definition_p064_l015_o01
    split
    · exact hX₁
    · rename_i h
      let v := Classical.choose (ChapterI.theorem_3 u h)
      have hv : u = ChapterI.successor v := (Classical.choose_spec (ChapterI.theorem_3 u h)).1
      by_cases hl : ξ.val (CutGapProgression X₁ A v)
      · exact hl
      · have hvlt : v < u := by
          rw [hv, ChapterI.lt_iff_val, ChapterI.successor_val]
          omega
        have hne : v ≠ u := by
          intro he
          have := (ChapterI.lt_iff_val v u).mp hvlt
          have := congrArg Natural.val he
          omega
        have hult := hu.2 v hl hne
        have := (ChapterI.lt_iff_val v u).mp hvlt
        have := (ChapterI.lt_iff_val u v).mp hult
        omega
  have equation : CutGapLowerEndpoint X₁ A u +ᵣ A = CutGapUpperEndpoint X₁ A u := by
    unfold CutGapLowerEndpoint unnumbered_definition_p064_l015_o01
    split
    · rename_i h
      simp only [CutGapUpperEndpoint, unnumbered_definition_p064_l015_o02,
        CutGapProgression, unnumbered_definition_p063_l048_o01, h]
      rw [ChapterII.theorem_102 (ChapterII.definition_26 1) A,
        ChapterII.Section5.RationalMultiplicationByOne]
    · rename_i h
      have hv := (Classical.choose_spec (ChapterI.theorem_3 u h)).1
      unfold CutGapUpperEndpoint unnumbered_definition_p064_l015_o02
        CutGapProgression unnumbered_definition_p063_l048_o01
      rw [ChapterII.theorem_93]
      exact congrArg (fun B => X₁ +ᵣ B)
        ((integer_multiple_successor _ A).symm.trans
          (congrArg (fun n => ChapterII.definition_26 n *ᵣ A) hv.symm))
  have hgt : ChapterII.definition_18 (CutGapUpperEndpoint X₁ A u)
      (CutGapLowerEndpoint X₁ A u) := equation ▸ ChapterII.theorem_94 _ A
  exact ⟨lower, hu.1, hgt,
    ((ChapterII.rational_subtraction_spec _ _ hgt).2 A equation).symm⟩
abbrev LeastCrossingEndpointsHaveExactGap := unnumbered_supporting_result_p064_l021_o01

/-- The difference class explicitly defined in Theorem 140, PDF 66, line 22. -/
def unnumbered_definition_p066_l022_o01 (ξ η : Cut) : Rational → Prop :=
  differenceLowerClass ξ η
abbrev DifferenceConstructionLowerClass := unnumbered_definition_p066_l022_o01

/-- X₂=U+Y in the downward-closure proof, PDF 66, line 39. -/
def unnumbered_definition_p066_l039_o01 (U Y : Rational) : Rational := U +ᵣ Y
abbrev DifferenceDownwardClosureCandidate := unnumbered_definition_p066_l039_o01

end Landau.FoundationsOfAnalysis.ChapterIII.Section3
