import Landau.FoundationsOfAnalysis.ChapterIV.NumberClasses

/-!
# Addition and negation of signed real numbers

Source: SRC-000372, Chapter IV §3, printed pp. 75–79 (PDF 89–93).
Opposite signs are added by comparing their positive cut magnitudes and using
the positive cut difference. Equality of magnitudes gives the new zero.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterIV

theorem cut_greater_irrefl (ξ : ChapterIII.Cut) : ¬ChapterIII.definition_30 ξ ξ :=
  fun h => (ChapterIII.theorem_123 ξ ξ).2.1 ⟨rfl, h⟩

theorem cut_greater_asymm {ξ η : ChapterIII.Cut} (h : ChapterIII.definition_30 ξ η) :
    ¬ChapterIII.definition_30 η ξ :=
  fun hr => (ChapterIII.theorem_123 ξ η).2.2.2 ⟨h, ChapterIII.theorem_121 hr⟩

/-- The positive-magnitude difference with its resulting sign. -/
noncomputable def signedCutDifference (ξ η : ChapterIII.Cut) : RealNumber := by
  classical
  exact if h : ChapterIII.definition_30 ξ η then
      .positive (ChapterIII.definition_35 ξ η h)
    else if h : ChapterIII.definition_30 η ξ then
      .negative (ChapterIII.definition_35 η ξ h)
    else .zero

/-- Definition 52, including the inherited positive-positive case. -/
noncomputable def definition_52 : RealNumber → RealNumber → RealNumber
  | .positive ξ, .positive η => .positive (ChapterIII.definition_34 ξ η)
  | .negative ξ, .negative η => .negative (ChapterIII.definition_34 ξ η)
  | .positive ξ, .negative η => signedCutDifference ξ η
  | .negative ξ, .positive η => signedCutDifference η ξ
  | .zero, Η => Η
  | Ξ, .zero => Ξ
noncomputable abbrev RealAddition := definition_52

theorem theorem_175 (Ξ Η : RealNumber) : definition_52 Ξ Η = definition_52 Η Ξ := by
  cases Ξ <;> cases Η <;> simp [definition_52, ChapterIII.theorem_130]
abbrev RealAdditionIsCommutative := theorem_175

/-- Definition 53 extends the already defined negative of a positive number. -/
def definition_53 : RealNumber → RealNumber
  | .positive ξ => .negative ξ
  | .zero => .zero
  | .negative ξ => .positive ξ
abbrev RealNegation := definition_53

theorem theorem_176 (Ξ : RealNumber) :
    (definition_45 Ξ .zero ↔ definition_46 (definition_53 Ξ) .zero) ∧
    (Ξ = .zero ↔ definition_53 Ξ = .zero) ∧
    (definition_46 Ξ .zero ↔ definition_45 (definition_53 Ξ) .zero) := by
  cases Ξ <;> simp [definition_45, definition_46, definition_53]
abbrev RealNegationReversesSign := theorem_176

theorem theorem_177 (Ξ : RealNumber) : definition_53 (definition_53 Ξ) = Ξ := by
  cases Ξ <;> rfl
abbrev RealNegationIsInvolutive := theorem_177

theorem theorem_178 (Ξ : RealNumber) : definition_44 (definition_53 Ξ) = definition_44 Ξ := by
  cases Ξ <;> rfl
abbrev RealNegationPreservesAbsoluteValue := theorem_178

theorem signedCutDifference_self (ξ : ChapterIII.Cut) : signedCutDifference ξ ξ = .zero := by
  simp [signedCutDifference, cut_greater_irrefl]

theorem theorem_179 (Ξ : RealNumber) : definition_52 Ξ (definition_53 Ξ) = .zero := by
  cases Ξ <;> simp [definition_52, definition_53, signedCutDifference_self]
abbrev RealPlusItsNegativeIsZero := theorem_179

theorem signedCutDifference_swap (ξ η : ChapterIII.Cut) :
    definition_53 (signedCutDifference ξ η) = signedCutDifference η ξ := by
  classical
  by_cases h : ChapterIII.definition_30 ξ η
  · simp [signedCutDifference, h, cut_greater_asymm h, definition_53]
  · by_cases hr : ChapterIII.definition_30 η ξ
    · simp [signedCutDifference, h, hr, definition_53]
    · simp [signedCutDifference, h, hr, definition_53]

theorem theorem_180 (Ξ Η : RealNumber) :
    definition_53 (definition_52 Ξ Η) = definition_52 (definition_53 Ξ) (definition_53 Η) := by
  cases Ξ <;> cases Η
  all_goals first | rfl | exact signedCutDifference_swap _ _
abbrev RealNegationDistributesOverAddition := theorem_180

/-- Definition 54: subtraction is addition of the negative. -/
noncomputable def definition_54 (Ξ Η : RealNumber) : RealNumber :=
  definition_52 Ξ (definition_53 Η)
noncomputable abbrev RealSubtraction := definition_54

theorem theorem_181 (Ξ Η : RealNumber) :
    definition_53 (definition_54 Ξ Η) = definition_54 Η Ξ := by
  simp only [definition_54, theorem_180, theorem_177]
  exact theorem_175 _ _
abbrev NegatingRealDifferenceReversesOperands := theorem_181

theorem signedCutDifference_signs (ξ η : ChapterIII.Cut) :
    (definition_45 (signedCutDifference ξ η) .zero ↔ ChapterIII.definition_30 ξ η) ∧
    (signedCutDifference ξ η = .zero ↔ ξ = η) ∧
    (definition_46 (signedCutDifference ξ η) .zero ↔ ChapterIII.definition_31 ξ η) := by
  classical
  rcases (ChapterIII.theorem_123 ξ η).1 with he | hg | hl
  · subst η
    have hn : ¬ChapterIII.definition_31 ξ ξ := fun h => cut_greater_irrefl ξ (ChapterIII.theorem_122 h)
    simp [signedCutDifference_self, definition_45, definition_46, cut_greater_irrefl, hn]
  · have he : ξ ≠ η := fun h => (ChapterIII.theorem_123 ξ η).2.1 ⟨h, hg⟩
    have hl : ¬ChapterIII.definition_31 ξ η := fun h => (ChapterIII.theorem_123 ξ η).2.2.2 ⟨hg, h⟩
    simp [signedCutDifference, hg, he, hl, definition_45, definition_46]
  · have hr := ChapterIII.theorem_122 hl
    have hn := cut_greater_asymm hr
    have he : ξ ≠ η := fun h => (ChapterIII.theorem_123 ξ η).2.2.1 ⟨h, hl⟩
    simp [signedCutDifference, hr, hn, he, hl, definition_45, definition_46]

theorem theorem_182 (Ξ Η : RealNumber) :
    (definition_45 (definition_54 Ξ Η) .zero ↔ definition_45 Ξ Η) ∧
    (definition_54 Ξ Η = .zero ↔ Ξ = Η) ∧
    (definition_46 (definition_54 Ξ Η) .zero ↔ definition_46 Ξ Η) := by
  cases Ξ <;> cases Η <;> simp only [definition_54, definition_53, definition_52]
  case positive.positive ξ η =>
    simpa only [definition_45, definition_46, definition_43.positive.injEq,
      cut_greater_reverse_iff ξ η] using signedCutDifference_signs ξ η
  case negative.negative ξ η =>
    simpa only [definition_45, definition_46, definition_43.negative.injEq,
      cut_greater_reverse_iff, eq_comm] using signedCutDifference_signs η ξ
  all_goals simp [definition_45, definition_46]
abbrev RealDifferenceSignCharacterizesOrder := theorem_182

theorem theorem_183 (Ξ Η : RealNumber) :
    (definition_45 Ξ Η ↔ definition_46 (definition_53 Ξ) (definition_53 Η)) ∧
    (Ξ = Η ↔ definition_53 Ξ = definition_53 Η) ∧
    (definition_46 Ξ Η ↔ definition_45 (definition_53 Ξ) (definition_53 Η)) := by
  have hd : definition_54 (definition_53 Η) (definition_53 Ξ) = definition_54 Ξ Η := by
    simp only [definition_54, theorem_177]
    exact theorem_175 _ _
  have h := theorem_182 (definition_53 Η) (definition_53 Ξ)
  rw [hd] at h
  refine ⟨(theorem_182 Ξ Η).1.symm.trans h.1, ?_, ?_⟩
  · constructor
    · exact congrArg definition_53
    · intro he
      have hn := congrArg definition_53 he
      simpa only [theorem_177] using hn
  · exact (theorem_182 Ξ Η).2.2.symm.trans h.2.2
abbrev RealNegationReversesOrder := theorem_183

theorem signedCutDifference_add_cancel (ξ η : ChapterIII.Cut) :
    signedCutDifference (ChapterIII.definition_34 ξ η) η = .positive ξ := by
  have hg : ChapterIII.definition_30 (ChapterIII.definition_34 ξ η) η := by
    rw [ChapterIII.theorem_130]
    exact ChapterIII.theorem_133 _ _
  have hd : ChapterIII.definition_35 (ChapterIII.definition_34 ξ η) η hg = ξ := by
    apply Eq.symm
    apply (ChapterIII.cut_subtraction_spec _ _ hg).2
    exact ChapterIII.theorem_130 _ _
  simp [signedCutDifference, hg, hd]

theorem theorem_184 (Ξ : RealNumber) :
    ∃ ξ η : ChapterIII.Cut, Ξ = definition_54 (.positive ξ) (.positive η) := by
  let one := ChapterIII.definition_41 (ChapterII.definition_26 (1 : ChapterI.Natural))
  cases Ξ with
  | positive ξ =>
    exact ⟨ChapterIII.definition_34 ξ one, one, (signedCutDifference_add_cancel ξ one).symm⟩
  | zero => exact ⟨one, one, (signedCutDifference_self one).symm⟩
  | negative ξ =>
    refine ⟨one, ChapterIII.definition_34 ξ one, ?_⟩
    change definition_43.negative ξ = signedCutDifference one (ChapterIII.definition_34 ξ one)
    rw [← signedCutDifference_swap, signedCutDifference_add_cancel]
    rfl
abbrev EveryRealIsDifferenceOfPositiveNumbers := theorem_184

namespace Section3

/-- The positive addition compatibility explicitly noted after Definition 52. -/
theorem unnumbered_supporting_result_p089_l033_o01 (ξ η : ChapterIII.Cut) :
    definition_52 (.positive ξ) (.positive η) = .positive (ChapterIII.definition_34 ξ η) := rfl
abbrev RealAdditionExtendsCutAddition := unnumbered_supporting_result_p089_l033_o01

/-- The two zero clauses in Definition 52 agree on their overlap. -/
theorem unnumbered_supporting_result_p089_l041_o01 : definition_52 .zero .zero = .zero := rfl
abbrev RealAdditionZeroClausesAgree := unnumbered_supporting_result_p089_l041_o01

/-- The compatibility note following Definition 54. -/
theorem unnumbered_supporting_result_p092_l009_o01 (ξ η : ChapterIII.Cut)
    (h : ChapterIII.definition_30 ξ η) :
    definition_54 (.positive ξ) (.positive η) = .positive (ChapterIII.definition_35 ξ η h) := by
  simp [definition_54, definition_52, definition_53, signedCutDifference, h]
abbrev RealSubtractionExtendsPositiveCutSubtraction := @unnumbered_supporting_result_p092_l009_o01

end Section3

end Landau.FoundationsOfAnalysis.ChapterIV
