import Landau.FoundationsOfAnalysis.ChapterIV.Multiplication

/-!
# Division by a nonzero real number

Source: SRC-000372, Chapter IV §4, printed pp. 87–88 (PDF 101–102).
The denominator's nonzero condition is an explicit argument. Inverses are
constructed from positive cut quotients and the denominator's sign.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterIV

theorem real_inverse_exists (Η : RealNumber) (hΗ : Η ≠ .zero) :
    ∃ I, definition_55 Η I = realOne := by
  let one := ChapterIII.definition_41 (ChapterII.definition_26 1)
  cases Η with
  | zero => exact False.elim (hΗ rfl)
  | positive η =>
    refine ⟨.positive (ChapterIII.definition_38 one η), ?_⟩
    exact congrArg definition_43.positive (ChapterIII.cut_division_spec one η).1
  | negative η =>
    refine ⟨.negative (ChapterIII.definition_38 one η), ?_⟩
    exact congrArg definition_43.positive (ChapterIII.cut_division_spec one η).1

theorem real_mul_left_cancel (Η : RealNumber) (hΗ : Η ≠ .zero) {Ξ Ζ : RealNumber}
    (he : definition_55 Η Ξ = definition_55 Η Ζ) : Ξ = Ζ := by
  have hd : definition_55 Η (definition_54 Ξ Ζ) = .zero := by
    rw [theorem_202, he]
    exact (theorem_182 _ _).2.1.mpr rfl
  have hz : definition_54 Ξ Ζ = .zero := ((theorem_192 _ _).mp hd).resolve_left hΗ
  exact (theorem_182 Ξ Ζ).2.1.mp hz

theorem theorem_204 (Ξ Η : RealNumber) (hΗ : Η ≠ .zero) :
    UniqueExists (fun Υ => definition_55 Η Υ = Ξ) := by
  rcases real_inverse_exists Η hΗ with ⟨I, hI⟩
  have hs : definition_55 Η (definition_55 I Ξ) = Ξ := by
    rw [← theorem_199, hI, theorem_194, theorem_195]
  refine ⟨definition_55 I Ξ, hs, ?_⟩
  intro Υ hΥ
  exact real_mul_left_cancel Η hΗ (hΥ.trans hs.symm)
abbrev NonzeroRealDivisionHasUniqueSolution := theorem_204

noncomputable def definition_56 (Ξ Η : RealNumber) (hΗ : Η ≠ .zero) : RealNumber :=
  Classical.choose (theorem_204 Ξ Η hΗ)
noncomputable abbrev RealQuotient := definition_56

theorem real_division_spec (Ξ Η : RealNumber) (hΗ : Η ≠ .zero) :
    definition_55 Η (definition_56 Ξ Η hΗ) = Ξ ∧
    ∀ Υ, definition_55 Η Υ = Ξ → Υ = definition_56 Ξ Η hΗ :=
  Classical.choose_spec (theorem_204 Ξ Η hΗ)

namespace Section4

/-- The compatibility note following Definition 56. -/
theorem unnumbered_supporting_result_p102_l025_o01 (ξ η : ChapterIII.Cut) :
    definition_56 (.positive ξ) (.positive η) (by intro h; cases h) =
      .positive (ChapterIII.definition_38 ξ η) := by
  apply Eq.symm
  apply (real_division_spec (.positive ξ) (.positive η) _).2
  exact congrArg definition_43.positive (ChapterIII.cut_division_spec ξ η).1
abbrev RealDivisionExtendsPositiveCutDivision := unnumbered_supporting_result_p102_l025_o01

end Section4

end Landau.FoundationsOfAnalysis.ChapterIV
