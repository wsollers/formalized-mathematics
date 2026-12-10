import Landau.FoundationsOfAnalysis.ChapterIII.RationalCuts

/-!
# Reciprocal cuts and division

Source: SRC-000372, Chapter III §4, printed pp. 57–60 (PDF 71–74).
The reciprocal lower class is expressed by an upper number U with U * D < 1.
Its equivalence with reciprocals of nonleast upper numbers is proved explicitly.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterIII

open ChapterII (Rational)
local infix:50 " <ᵣ " => ChapterII.definition_19
local infixl:65 " +ᵣ " => ChapterII.definition_22
local infixl:70 " *ᵣ " => ChapterII.definition_24
local infixl:70 " *𝚌 " => definition_36

theorem rational_product_lt_quotient (A B C : Rational) :
    A *ᵣ B <ᵣ C ↔ A <ᵣ ChapterII.definition_27 C B := by
  have he := (ChapterII.rational_division_spec C B).1
  constructor
  · intro h
    apply (ChapterII.theorem_106 A (ChapterII.definition_27 C B) B).2.2
    rw [ChapterII.theorem_102 (ChapterII.definition_27 C B) B, he]
    exact h
  · intro h
    have hm := (ChapterII.theorem_105 A (ChapterII.definition_27 C B) B).2.2 h
    rw [ChapterII.theorem_102 (ChapterII.definition_27 C B) B, he] at hm
    exact hm

def reciprocalLowerClass (ξ : Cut) (D : Rational) : Prop :=
  ∃ U, ¬ ξ.val U ∧ U *ᵣ D <ᵣ ChapterII.definition_26 1

theorem upper_not_least_iff (ξ : Cut) (X : Rational) :
    (¬ ∀ V, ¬ ξ.val V → V ≠ X → X <ᵣ V) ↔ ∃ V, ¬ ξ.val V ∧ V <ᵣ X := by
  classical
  constructor
  · intro h
    by_cases smaller : ∃ V, ¬ ξ.val V ∧ V <ᵣ X
    · exact smaller
    · apply False.elim
      apply h
      intro V hV hne
      rcases (ChapterII.theorem_81 V X).1 with he | hg | hl
      · exact False.elim (hne he)
      · exact ChapterII.theorem_82 hg
      · exact False.elim (smaller ⟨V, hV, hl⟩)
  · rintro ⟨V, hV, hVX⟩ least
    have hne : V ≠ X := by
      intro he
      exact (ChapterII.theorem_81 V X).2.2.1 ⟨he, hVX⟩
    exact (ChapterII.theorem_81 V X).2.2.2
      ⟨ChapterII.theorem_83 (least V hV hne), hVX⟩

/-- The smaller upper witness excludes a possible least upper number. -/
theorem reciprocalLowerClass_iff (ξ : Cut) (D : Rational) :
    reciprocalLowerClass ξ D ↔
      ∃ X, ¬ ξ.val X ∧ (∃ V, ¬ ξ.val V ∧ V <ᵣ X) ∧
        D = ChapterII.definition_27 (ChapterII.definition_26 1) X := by
  constructor
  · rintro ⟨U, hU, hUD⟩
    let X := ChapterII.definition_27 (ChapterII.definition_26 1) D
    have hUX : U <ᵣ X := (rational_product_lt_quotient _ _ _).mp hUD
    have he : X *ᵣ D = ChapterII.definition_26 1 := by
      rw [ChapterII.theorem_102 X D]
      exact (ChapterII.rational_division_spec (ChapterII.definition_26 1) D).1
    exact ⟨X, theorem_119 ξ hU (ChapterII.theorem_83 hUX), ⟨U, hU, hUX⟩,
      (ChapterII.rational_division_spec (ChapterII.definition_26 1) X).2 D he⟩
  · rintro ⟨X, _, ⟨V, hV, hVX⟩, rfl⟩
    have hm := (ChapterII.theorem_105 V X
      (ChapterII.definition_27 (ChapterII.definition_26 1) X)).2.2 hVX
    rw [(ChapterII.rational_division_spec (ChapterII.definition_26 1) X).1] at hm
    exact ⟨V, hV, hm⟩

theorem reciprocal_class_is_cut (ξ : Cut) : definition_28 (reciprocalLowerClass ξ) := by
  apply (Section1.CutCharacterization _).mpr
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases ξ.property.2.1 with ⟨U, hU⟩
    rcases ChapterII.theorem_89 U with ⟨X, hX⟩
    exact ⟨ChapterII.definition_27 (ChapterII.definition_26 1) X,
      (reciprocalLowerClass_iff ξ _).mpr ⟨X, theorem_119 ξ hU hX,
        ⟨U, hU, ChapterII.theorem_82 hX⟩, rfl⟩⟩
  · rcases ξ.property.1 with ⟨X, hX⟩
    refine ⟨ChapterII.definition_27 (ChapterII.definition_26 1) X, ?_⟩
    rintro ⟨U, hU, hm⟩
    have hXU := ξ.property.2.2.1 X U hX hU
    have hl := (ChapterII.theorem_105 X U
      (ChapterII.definition_27 (ChapterII.definition_26 1) X)).2.2 hXU
    rw [(ChapterII.rational_division_spec (ChapterII.definition_26 1) X).1] at hl
    exact (ChapterII.theorem_81 _ _).2.2.2 ⟨ChapterII.theorem_83 hl, hm⟩
  · rintro D E ⟨U, hU, hUD⟩ hED
    have hm := (ChapterII.theorem_105 E D U).2.2 hED
    rw [ChapterII.theorem_102 E U, ChapterII.theorem_102 D U] at hm
    exact ⟨U, hU, ChapterII.theorem_86 hm hUD⟩
  · rintro D ⟨U, hU, hUD⟩
    rw [ChapterII.theorem_102 U D] at hUD
    have hD := (rational_product_lt_quotient _ _ _).mp hUD
    rcases ChapterII.theorem_91 hD with ⟨E, hDE, hE⟩
    have hm := (rational_product_lt_quotient E U (ChapterII.definition_26 1)).mpr hE
    rw [ChapterII.theorem_102 E U] at hm
    exact ⟨E, ⟨U, hU, hm⟩, hDE⟩

def reciprocalCut (ξ : Cut) : Cut := ⟨reciprocalLowerClass ξ, reciprocal_class_is_cut ξ⟩

/-- The lower/upper approximation used in the reverse inclusion of Theorem 152.
It follows from the exact additive gap with size (1 - U)X. -/
theorem cut_multiplicative_gap (ξ : Cut) (U : Rational)
    (hU : U <ᵣ ChapterII.definition_26 1) :
    ∃ L H, ξ.val L ∧ ¬ ξ.val H ∧ U *ᵣ H <ᵣ L := by
  let one := ChapterII.definition_26 1
  let B := ChapterII.definition_23 one U (ChapterII.theorem_83 hU)
  have hBU : B +ᵣ U = one := by
    rw [ChapterII.theorem_92 B U]
    exact (ChapterII.rational_subtraction_spec one U (ChapterII.theorem_83 hU)).1
  rcases ξ.property.1 with ⟨X, hX⟩
  rcases cut_gap_exists ξ (B *ᵣ X) with ⟨L, hL, hH⟩
  let H := L +ᵣ (B *ᵣ X)
  have hXH : X <ᵣ H := ξ.property.2.2.1 X H hX hH
  have hm := (ChapterII.theorem_105 X H B).2.2 hXH
  rw [ChapterII.theorem_102 X B, ChapterII.theorem_102 H B] at hm
  have total : (B *ᵣ H) +ᵣ (U *ᵣ H) = H := by
    rw [ChapterII.theorem_102 B H, ChapterII.theorem_102 U H,
      ← ChapterII.theorem_104, hBU]
    exact ChapterII.Section5.RationalMultiplicationByOne H
  have hs := (ChapterII.theorem_96 (B *ᵣ X) (B *ᵣ H) (U *ᵣ H)).2.2 hm
  rw [total, ChapterII.theorem_92 (B *ᵣ X) (U *ᵣ H)] at hs
  exact ⟨L, H, hL, hH, (ChapterII.theorem_97 (U *ᵣ H) L (B *ᵣ X)).2.2 hs⟩

theorem reciprocalCut_product (ξ : Cut) :
    (ξ *𝚌 reciprocalCut ξ) = definition_37 (ChapterII.definition_26 1) := by
  apply Subtype.ext
  funext W
  apply propext
  constructor
  · rintro ⟨X, D, hX, ⟨U, hU, hUD⟩, rfl⟩
    have hm := (ChapterII.theorem_105 X U D).2.2 (ξ.property.2.2.1 X U hX hU)
    exact ChapterII.theorem_86 hm hUD
  · intro hW
    rcases cut_multiplicative_gap ξ W hW with ⟨L, H, hL, hH, hgap⟩
    let D := ChapterII.definition_27 W L
    have he : L *ᵣ D = W := (ChapterII.rational_division_spec W L).1
    have hD : H *ᵣ D <ᵣ ChapterII.definition_26 1 := by
      apply (ChapterII.theorem_106 (H *ᵣ D) (ChapterII.definition_26 1) L).2.2
      rw [ChapterII.theorem_103 H D L, ChapterII.theorem_102 D L, he,
        ChapterII.theorem_102 (ChapterII.definition_26 1) L,
        ChapterII.Section5.RationalMultiplicationByOne L, ChapterII.theorem_102 H W]
      exact hgap
    exact ⟨L, D, hL, ⟨H, hH, hD⟩, he.symm⟩

/-- Theorem 152 asserts existence; uniqueness is supplied in Theorem 153. -/
theorem theorem_152 (ξ : Cut) :
    ∃ υ, (ξ *𝚌 υ) = definition_37 (ChapterII.definition_26 1) :=
  ⟨reciprocalCut ξ, reciprocalCut_product ξ⟩
abbrev ReciprocalCutExists := theorem_152

theorem theorem_153 (ξ η : Cut) : UniqueExists (fun υ => (η *𝚌 υ) = ξ) := by
  rcases theorem_152 η with ⟨τ, hτ⟩
  have he : (η *𝚌 (τ *𝚌 ξ)) = ξ := by
    rw [← theorem_143, hτ, theorem_142 _ ξ, theorem_151]
  refine ⟨τ *𝚌 ξ, he, ?_⟩
  intro υ hυ
  apply (theorem_146 υ (τ *𝚌 ξ) η).2.1
  rw [theorem_142 υ η, theorem_142 (τ *𝚌 ξ) η, hυ, he]
abbrev CutDivisionExistsAndIsUnique := theorem_153

/-- Definition 38 names the unique solution from Theorem 153. -/
noncomputable def definition_38 (ξ η : Cut) : Cut := Classical.choose (theorem_153 ξ η)
noncomputable abbrev CutDivision := definition_38

theorem cut_division_spec (ξ η : Cut) :
    (η *𝚌 definition_38 ξ η) = ξ ∧ ∀ υ, (η *𝚌 υ) = ξ → υ = definition_38 ξ η :=
  Classical.choose_spec (theorem_153 ξ η)

namespace Section4

/-- The set construction in the proof of Theorem 152 (PDF 72, line 9),
with the possible least upper number excluded explicitly. -/
theorem unnumbered_supporting_result_p072_l009_o01 (ξ : Cut) :
    definition_28 (fun D => ∃ X, ¬ ξ.val X ∧
      (¬ ∀ V, ¬ ξ.val V → V ≠ X → X <ᵣ V) ∧
      D = ChapterII.definition_27 (ChapterII.definition_26 1) X) := by
  have he : (fun D => ∃ X, ¬ ξ.val X ∧
      (¬ ∀ V, ¬ ξ.val V → V ≠ X → X <ᵣ V) ∧
      D = ChapterII.definition_27 (ChapterII.definition_26 1) X) = reciprocalLowerClass ξ := by
    funext D
    apply propext
    simp only [upper_not_least_iff, reciprocalLowerClass_iff]
  rw [he]
  exact reciprocal_class_is_cut ξ
abbrev ReciprocalsOfNonleastUpperNumbersFormCut := unnumbered_supporting_result_p072_l009_o01

end Section4

end Landau.FoundationsOfAnalysis.ChapterIII
