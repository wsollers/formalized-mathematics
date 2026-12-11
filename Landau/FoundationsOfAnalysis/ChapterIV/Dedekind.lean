import Landau.FoundationsOfAnalysis.ChapterIV.Division

/-!
# Dedekind's fundamental theorem

Source: SRC-000372, Chapter IV §5, printed pp. 89–91 (PDF 103–105).
A division into two classes is represented by its first-class predicate; the
second class is its complement, so disjointness and exhaustiveness are exact.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterIV

open ChapterIII (Cut)
local infix:50 " <ℝ " => definition_46
local infix:50 " >ℝ " => definition_45
local infix:50 " ≤ℝ " => definition_48

def RealPartition (A : RealNumber → Prop) : Prop :=
  (∃ Ξ, A Ξ) ∧ (∃ Η, ¬A Η) ∧ ∀ Ξ Η, A Ξ → ¬A Η → Ξ <ℝ Η

def RealPartitionBoundary (A : RealNumber → Prop) (Ξ : RealNumber) : Prop :=
  (∀ Η, Η <ℝ Ξ → A Η) ∧ (∀ Η, Η >ℝ Ξ → ¬A Η)

theorem real_lt_irrefl (Ξ : RealNumber) : ¬Ξ <ℝ Ξ :=
  fun h => (theorem_167 Ξ Ξ).2.2.1 ⟨rfl, h⟩

theorem real_lt_asymm {Ξ Η : RealNumber} (h : Ξ <ℝ Η) : ¬Η <ℝ Ξ :=
  fun hr => real_lt_irrefl Ξ (theorem_171 h hr)

theorem real_le_not_reverse_lt {Ξ Η : RealNumber} (h : Ξ ≤ℝ Η) : ¬Η <ℝ Ξ := by
  rcases h with hl | he
  · exact real_lt_asymm hl
  · subst Η
    exact real_lt_irrefl Ξ

theorem real_boundary_iff_bounds (A : RealNumber → Prop) (Ξ : RealNumber) :
    RealPartitionBoundary A Ξ ↔
      (∀ Η, A Η → Η ≤ℝ Ξ) ∧ (∀ Η, ¬A Η → Ξ ≤ℝ Η) := by
  classical
  constructor
  · intro h
    constructor
    · intro Η hΗ
      rcases (theorem_167 Η Ξ).1 with he | hg | hl
      · exact Or.inr he
      · exact False.elim (h.2 Η hg hΗ)
      · exact Or.inl hl
    · intro Η hΗ
      rcases (theorem_167 Ξ Η).1 with he | hg | hl
      · exact Or.inr he
      · exact False.elim (hΗ (h.1 Η hg))
      · exact Or.inl hl
  · intro h
    constructor
    · intro Η hΗ
      by_cases ha : A Η
      · exact ha
      · exact False.elim (real_le_not_reverse_lt (h.2 Η ha) hΗ)
    · intro Η hΗ ha
      exact real_le_not_reverse_lt (h.1 Η ha) hΗ

theorem cut_lower_mono {ξ η : Cut} (h : ChapterIII.definition_31 ξ η)
    {X : ChapterII.Rational} (hX : ξ.val X) : η.val X := by
  classical
  by_cases hη : η.val X
  · exact hη
  · exact False.elim ((ChapterIII.theorem_123 ξ η).2.2.2 ⟨⟨X, hX, hη⟩, h⟩)

def partitionLowerUnion (A : RealNumber → Prop) (X : ChapterII.Rational) : Prop :=
  ∃ ξ : Cut, A (.positive ξ) ∧ ξ.val X

theorem positive_partition_upper (A : RealNumber → Prop) (hA : RealPartition A)
    (hp : ∃ ξ : Cut, A (.positive ξ)) : ∃ η : Cut, ¬A (.positive η) := by
  rcases hp with ⟨ξ, hξ⟩
  rcases hA.2.1 with ⟨Η, hΗ⟩
  have hl := hA.2.2 (.positive ξ) Η hξ hΗ
  cases Η with
  | positive η => exact ⟨η, hΗ⟩
  | zero => exact False.elim hl
  | negative η => exact False.elim hl

theorem partitionLowerUnion_is_cut (A : RealNumber → Prop) (hA : RealPartition A)
    (hp : ∃ ξ : Cut, A (.positive ξ)) : ChapterIII.definition_28 (partitionLowerUnion A) := by
  apply (ChapterIII.Section1.CutCharacterization _).mpr
  rcases hp with ⟨ξ, hξ⟩
  rcases positive_partition_upper A hA ⟨ξ, hξ⟩ with ⟨η, hη⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases ξ.property.1 with ⟨X, hX⟩
    exact ⟨X, ξ, hξ, hX⟩
  · rcases η.property.2.1 with ⟨U, hU⟩
    refine ⟨U, ?_⟩
    rintro ⟨ζ, hζ, hζU⟩
    exact hU (cut_lower_mono (ChapterIII.theorem_121 (hA.2.2 _ _ hζ hη)) hζU)
  · intro X Y hX hYX
    rcases hX with ⟨ζ, hζ, hζX⟩
    exact ⟨ζ, hζ, ChapterIII.theorem_120 ζ hζX hYX⟩
  · intro X hX
    rcases hX with ⟨ζ, hζ, hζX⟩
    rcases ((ChapterIII.Section1.CutCharacterization _).mp ζ.property).2.2.2 X hζX with ⟨Y, hY, hXY⟩
    exact ⟨Y, ⟨ζ, hζ, hY⟩, hXY⟩

def positivePartitionCut (A : RealNumber → Prop) (hA : RealPartition A)
    (hp : ∃ ξ : Cut, A (.positive ξ)) : Cut :=
  ⟨partitionLowerUnion A, partitionLowerUnion_is_cut A hA hp⟩

theorem positive_partition_boundary (A : RealNumber → Prop) (hA : RealPartition A)
    (hp : ∃ ξ : Cut, A (.positive ξ)) :
    RealPartitionBoundary A (.positive (positivePartitionCut A hA hp)) := by
  apply (real_boundary_iff_bounds _ _).mpr
  constructor
  · intro Η hΗ
    cases Η with
    | positive η =>
      rcases (ChapterIII.theorem_123 η (positivePartitionCut A hA hp)).1 with he | hg | hl
      · exact Or.inr (congrArg definition_43.positive he)
      · rcases hg with ⟨X, hX, hn⟩
        exact False.elim (hn ⟨η, hΗ, hX⟩)
      · exact Or.inl (ChapterIII.theorem_122 hl)
    | zero => exact Or.inl trivial
    | negative η => exact Or.inl trivial
  · intro Η hΗ
    cases Η with
    | positive η =>
      rcases (ChapterIII.theorem_123 (positivePartitionCut A hA hp) η).1 with he | hg | hl
      · exact Or.inr (congrArg definition_43.positive he)
      · rcases hg with ⟨X, ⟨ζ, hζ, hζX⟩, hn⟩
        exact False.elim (hn (cut_lower_mono (ChapterIII.theorem_121 (hA.2.2 _ _ hζ hΗ)) hζX))
      · exact Or.inl (ChapterIII.theorem_122 hl)
    | zero =>
      rcases hp with ⟨ξ, hξ⟩
      exact False.elim (hA.2.2 _ _ hξ hΗ)
    | negative η =>
      rcases hp with ⟨ξ, hξ⟩
      exact False.elim (hA.2.2 _ _ hξ hΗ)

theorem real_order_dense {Ξ Η : RealNumber} (h : Ξ <ℝ Η) :
    ∃ Ζ, Ξ <ℝ Ζ ∧ Ζ <ℝ Η := by
  cases Ξ with
  | positive ξ =>
    cases Η with
    | positive η =>
      rcases ChapterIII.theorem_159 (ChapterIII.theorem_121 h) with ⟨X, hξX, hXη⟩
      exact ⟨.positive (ChapterIII.definition_41 X), ChapterIII.theorem_122 hξX, ChapterIII.theorem_122 hXη⟩
    | zero => exact False.elim h
    | negative η => exact False.elim h
  | zero =>
    cases Η with
    | positive η =>
      rcases η.property.1 with ⟨X, hX⟩
      exact ⟨.positive (ChapterIII.definition_41 X), trivial,
        ChapterIII.theorem_122 ((ChapterIII.theorem_158 η X).1.mp hX)⟩
    | zero => exact False.elim h
    | negative η => exact False.elim h
  | negative ξ =>
    cases Η with
    | positive η => exact ⟨.zero, trivial, trivial⟩
    | zero =>
      rcases ξ.property.1 with ⟨X, hX⟩
      exact ⟨.negative (ChapterIII.definition_41 X), (ChapterIII.theorem_158 ξ X).1.mp hX, trivial⟩
    | negative η =>
      rcases ChapterIII.theorem_159 h with ⟨X, hηX, hXξ⟩
      exact ⟨.negative (ChapterIII.definition_41 X), hXξ, hηX⟩

theorem real_partition_boundary_unique {A : RealNumber → Prop} {Ξ Η : RealNumber}
    (hΞ : RealPartitionBoundary A Ξ) (hΗ : RealPartitionBoundary A Η) : Ξ = Η := by
  rcases (theorem_167 Ξ Η).1 with he | hg | hl
  · exact he
  · rcases real_order_dense hg with ⟨Ζ, hΗΖ, hΖΞ⟩
    exact False.elim (hΗ.2 Ζ hΗΖ (hΞ.1 Ζ hΖΞ))
  · rcases real_order_dense hl with ⟨Ζ, hΞΖ, hΖΗ⟩
    exact False.elim (hΞ.2 Ζ hΞΖ (hΗ.1 Ζ hΖΗ))

theorem reflected_real_partition (A : RealNumber → Prop) (hA : RealPartition A) :
    RealPartition (fun Ξ => ¬A (definition_53 Ξ)) := by
  classical
  rcases hA.1 with ⟨Ξ, hΞ⟩
  rcases hA.2.1 with ⟨Η, hΗ⟩
  refine ⟨⟨definition_53 Η, ?_⟩, ⟨definition_53 Ξ, ?_⟩, ?_⟩
  · simpa only [theorem_177] using hΗ
  · simpa only [theorem_177, Classical.not_not] using hΞ
  · intro X Y hX hY
    exact (theorem_183 X Y).2.2.mpr (hA.2.2 _ _ (Classical.not_not.mp hY) hX)

theorem theorem_205 (A : RealNumber → Prop) (hA : RealPartition A) :
    UniqueExists (RealPartitionBoundary A) := by
  classical
  have hex : ∃ Ξ, RealPartitionBoundary A Ξ := by
    by_cases hp : ∃ ξ : Cut, A (.positive ξ)
    · exact ⟨.positive (positivePartitionCut A hA hp), positive_partition_boundary A hA hp⟩
    · by_cases hn : ∃ ξ : Cut, ¬A (.negative ξ)
      · let B := fun Ξ => ¬A (definition_53 Ξ)
        have hB := reflected_real_partition A hA
        have hpB : ∃ ξ : Cut, B (.positive ξ) := hn
        let S := definition_43.positive (positivePartitionCut B hB hpB)
        have hs : RealPartitionBoundary B S := positive_partition_boundary B hB hpB
        refine ⟨definition_53 S, ?_, ?_⟩
        · intro Η hΗ
          have hr := (theorem_183 Η (definition_53 S)).2.2.mp hΗ
          rw [theorem_177] at hr
          have hh := hs.2 (definition_53 Η) hr
          simpa only [B, theorem_177, Classical.not_not] using hh
        · intro Η hΗ
          have hr := (theorem_183 Η (definition_53 S)).1.mp hΗ
          rw [theorem_177] at hr
          have hh := hs.1 (definition_53 Η) hr
          simpa only [B, theorem_177] using hh
      · refine ⟨.zero, ?_, ?_⟩
        · intro Η hΗ
          cases Η with
          | positive η => exact False.elim hΗ
          | zero => exact False.elim hΗ
          | negative η => exact Classical.byContradiction (fun ha => hn ⟨η, ha⟩)
        · intro Η hΗ ha
          cases Η with
          | positive η => exact hp ⟨η, ha⟩
          | zero => exact False.elim hΗ
          | negative η => exact False.elim hΗ
  rcases hex with ⟨Ξ, hΞ⟩
  exact ⟨Ξ, hΞ, fun Η hΗ => real_partition_boundary_unique hΗ hΞ⟩
abbrev DedekindsFundamentalTheorem := theorem_205

theorem real_partition_downward {A : RealNumber → Prop} (hA : RealPartition A)
    {Ξ Η : RealNumber} (hΞ : A Ξ) (hΗ : Η <ℝ Ξ) : A Η := by
  classical
  by_cases ha : A Η
  · exact ha
  · exact False.elim (real_lt_asymm hΗ (hA.2.2 Ξ Η hΞ ha))

theorem partitionLowerUnion_iff (A : RealNumber → Prop) (hA : RealPartition A)
    (X : ChapterII.Rational) :
    partitionLowerUnion A X ↔ A (.positive (ChapterIII.definition_41 X)) ∧
      ∃ Y : ChapterII.Rational, A (.positive (ChapterIII.definition_41 Y)) ∧ ChapterII.definition_19 X Y := by
  constructor
  · rintro ⟨ξ, hξ, hX⟩
    rcases ((ChapterIII.Section1.CutCharacterization _).mp ξ.property).2.2.2 X hX with ⟨Y, hY, hXY⟩
    exact ⟨real_partition_downward hA hξ (ChapterIII.theorem_122 ((ChapterIII.theorem_158 ξ X).1.mp hX)),
      Y, real_partition_downward hA hξ (ChapterIII.theorem_122 ((ChapterIII.theorem_158 ξ Y).1.mp hY)), hXY⟩
  · rintro ⟨_, Y, hY, hXY⟩
    exact ⟨ChapterIII.definition_41 Y, hY, hXY⟩

theorem real_upper_exists (Ξ : RealNumber) : ∃ Η, Ξ <ℝ Η := by
  have h : realOne >ℝ definition_43.zero := trivial
  have hs := (theorem_188 realOne .zero Ξ).1 h
  change definition_52 realOne Ξ >ℝ Ξ at hs
  exact ⟨definition_52 realOne Ξ, hs⟩

theorem real_lower_exists (Ξ : RealNumber) : ∃ Η, Η <ℝ Ξ := by
  rcases real_upper_exists (definition_53 Ξ) with ⟨Η, hΗ⟩
  have h := (theorem_183 Η (definition_53 Ξ)).1.mp hΗ
  rw [theorem_177] at h
  exact ⟨definition_53 Η, h⟩

theorem strict_boundary_partition (Ξ : RealNumber) : RealPartition (fun Η => Η <ℝ Ξ) := by
  refine ⟨real_lower_exists Ξ, ⟨Ξ, real_lt_irrefl Ξ⟩, ?_⟩
  intro Η Ζ hΗ hΖ
  rcases (theorem_167 Ζ Ξ).1 with he | hg | hl
  · exact he ▸ hΗ
  · exact theorem_171 hΗ hg
  · exact False.elim (hΖ hl)

theorem nonstrict_boundary_partition (Ξ : RealNumber) : RealPartition (fun Η => Η ≤ℝ Ξ) := by
  rcases real_upper_exists Ξ with ⟨Ζ, hΖ⟩
  refine ⟨⟨Ξ, Or.inr rfl⟩, ⟨Ζ, fun h => real_le_not_reverse_lt h hΖ⟩, ?_⟩
  intro Η Υ hΗ hΥ
  rcases (theorem_167 Υ Ξ).1 with he | hg | hl
  · exact False.elim (hΥ (Or.inr he))
  · exact theorem_172 (Or.inl ⟨hΗ, hg⟩)
  · exact False.elim (hΥ (Or.inl hl))

theorem strict_partition_has_boundary (Ξ : RealNumber) :
    RealPartitionBoundary (fun Η => Η <ℝ Ξ) Ξ :=
  ⟨fun _ h => h, fun _ h => real_lt_asymm h⟩

theorem nonstrict_partition_has_boundary (Ξ : RealNumber) :
    RealPartitionBoundary (fun Η => Η ≤ℝ Ξ) Ξ :=
  ⟨fun _ h => Or.inl h, fun _ h hl => real_le_not_reverse_lt hl h⟩

theorem real_boundary_classifies_partition (A : RealNumber → Prop) (Ξ : RealNumber) :
    RealPartitionBoundary A Ξ ↔ A = (fun Η => Η <ℝ Ξ) ∨ A = (fun Η => Η ≤ℝ Ξ) := by
  classical
  constructor
  · intro h
    by_cases ha : A Ξ
    · apply Or.inr
      funext Η
      apply propext
      constructor
      · exact (real_boundary_iff_bounds A Ξ).mp h |>.1 Η
      · intro hl
        rcases hl with hl | he
        · exact h.1 Η hl
        · exact he ▸ ha
    · apply Or.inl
      funext Η
      apply propext
      constructor
      · intro hΗ
        rcases ((real_boundary_iff_bounds A Ξ).mp h).1 Η hΗ with hl | he
        · exact hl
        · exact False.elim (ha (he ▸ hΗ))
      · exact h.1 Η
  · rintro (rfl | rfl)
    · exact strict_partition_has_boundary Ξ
    · exact nonstrict_partition_has_boundary Ξ

namespace Section5

/-- The equivalent bounds formulation within Theorem 205. -/
theorem unnumbered_supporting_result_p103_l018_o01 (A : RealNumber → Prop) (Ξ : RealNumber) :
    RealPartitionBoundary A Ξ ↔
      (∀ Η, A Η → Η ≤ℝ Ξ) ∧ (∀ Η, ¬A Η → Ξ ≤ℝ Η) :=
  real_boundary_iff_bounds A Ξ
abbrev DedekindBoundaryIsEquivalentToClassBounds := unnumbered_supporting_result_p103_l018_o01

/-- The two distinct divisions in the preliminary remark, with exhaustive classification. -/
theorem unnumbered_supporting_result_p103_l021_o01 (Ξ : RealNumber) :
    RealPartition (fun Η => Η <ℝ Ξ) ∧ RealPartition (fun Η => Η ≤ℝ Ξ) ∧
    (fun Η => Η <ℝ Ξ) ≠ (fun Η => Η ≤ℝ Ξ) ∧
    ∀ A : RealNumber → Prop, RealPartitionBoundary A Ξ ↔
      A = (fun Η => Η <ℝ Ξ) ∨ A = (fun Η => Η ≤ℝ Ξ) := by
  refine ⟨strict_boundary_partition Ξ, nonstrict_boundary_partition Ξ, ?_,
    fun A => real_boundary_classifies_partition A Ξ⟩
  intro he
  have h : Ξ <ℝ Ξ := Eq.mpr (congrFun he Ξ) (Or.inr rfl)
  exact real_lt_irrefl Ξ h
abbrev EveryRealDeterminesExactlyTwoDedekindDivisions := unnumbered_supporting_result_p103_l021_o01

/-- Landau's positive-rational first class with any greatest member removed. -/
theorem unnumbered_supporting_result_p103_l048_o01 (A : RealNumber → Prop)
    (hA : RealPartition A) (hp : ∃ ξ : Cut, A (.positive ξ)) :
    ChapterIII.definition_28 (fun X => A (.positive (ChapterIII.definition_41 X)) ∧
      ∃ Y : ChapterII.Rational, A (.positive (ChapterIII.definition_41 Y)) ∧ ChapterII.definition_19 X Y) := by
  have he : (fun X => A (.positive (ChapterIII.definition_41 X)) ∧
      ∃ Y : ChapterII.Rational, A (.positive (ChapterIII.definition_41 Y)) ∧ ChapterII.definition_19 X Y) =
      partitionLowerUnion A := funext fun X => propext (partitionLowerUnion_iff A hA X).symm
  rw [he]
  exact partitionLowerUnion_is_cut A hA hp
abbrev DedekindPositiveRationalLowerClassFormsCut := unnumbered_supporting_result_p103_l048_o01

end Section5

end Landau.FoundationsOfAnalysis.ChapterIV

