import Rudin.PrinciplesOfMathematicalAnalysis.Chapter01.OrderedSets
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Chapter 1, Examples 1.9, Definition 1.10, Theorem 1.11; PDF 13–14. -/

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter01

theorem example_1_9a_upperBounds :
    upperBounds RationalsBelowSquareRootTwo = RationalsAboveSquareRootTwo := by
  ext b
  constructor
  · intro hb
    have h1 : (1 : ℚ) ∈ RationalsBelowSquareRootTwo := by norm_num [RationalsBelowSquareRootTwo, definition_P011L023]
    have hp : 0 < b := lt_of_lt_of_le (by norm_num) (hb h1)
    refine ⟨hp, ?_⟩
    by_contra hn
    have hs : b ^ 2 < 2 := lt_of_le_of_ne (le_of_not_gt hn) (example_1_1 b)
    obtain ⟨q, hq, hlt⟩ := claim_P011L028 b ⟨hp, hs⟩
    exact (not_le_of_gt hlt) (hb hq)
  · rintro ⟨hb, hs⟩ a ⟨ha, has⟩
    nlinarith
abbrev UpperBoundsOfRationalsBelowSquareRootTwo := @example_1_9a_upperBounds

theorem example_1_9a_bddAbove : BddAbove RationalsBelowSquareRootTwo := by
  refine ⟨2, ?_⟩
  rw [example_1_9a_upperBounds]
  norm_num [RationalsAboveSquareRootTwo, definition_P011L024]
abbrev RationalsBelowSquareRootTwoAreBoundedAbove := @example_1_9a_bddAbove

theorem example_1_9a_noSupremum : ¬ ∃ a : ℚ, IsLUB RationalsBelowSquareRootTwo a := by
  rintro ⟨a, ha⟩
  have hab : a ∈ RationalsAboveSquareRootTwo := example_1_9a_upperBounds ▸ ha.1
  obtain ⟨q, hq, hqa⟩ := claim_P011L029 a hab
  have hqu : q ∈ upperBounds RationalsBelowSquareRootTwo := example_1_9a_upperBounds.symm ▸ hq
  exact (not_le_of_gt hqa) (ha.2 hqu)
abbrev RationalsBelowSquareRootTwoHaveNoSupremum := @example_1_9a_noSupremum

theorem example_1_9a_lowerBounds :
    lowerBounds RationalsAboveSquareRootTwo = RationalsBelowSquareRootTwo ∪ Set.Iic 0 := by
  ext a
  constructor
  · intro ha
    by_cases hp : a ≤ 0
    · exact Or.inr hp
    · have hp : 0 < a := lt_of_not_ge hp
      left
      refine ⟨hp, ?_⟩
      by_contra hn
      have hs : 2 < a ^ 2 := lt_of_le_of_ne (le_of_not_gt hn) (example_1_1 a).symm
      obtain ⟨q, hq, hqa⟩ := claim_P011L029 a ⟨hp, hs⟩
      exact (not_le_of_gt hqa) (ha hq)
  · rintro (⟨hp, hs⟩ | hn) b ⟨hb, hbs⟩
    · nlinarith
    · exact le_trans hn hb.le
abbrev LowerBoundsOfRationalsAboveSquareRootTwo := @example_1_9a_lowerBounds

theorem example_1_9a_bddBelow : BddBelow RationalsAboveSquareRootTwo := by
  refine ⟨0, ?_⟩
  rw [example_1_9a_lowerBounds]
  exact Or.inr (show (0 : ℚ) ≤ 0 from le_rfl)
abbrev RationalsAboveSquareRootTwoAreBoundedBelow := @example_1_9a_bddBelow

theorem example_1_9a_noInfimum : ¬ ∃ a : ℚ, IsGLB RationalsAboveSquareRootTwo a := by
  rintro ⟨a, ha⟩
  have ham : a ∈ RationalsBelowSquareRootTwo ∪ Set.Iic 0 := example_1_9a_lowerBounds ▸ ha.1
  rcases ham with ham | ham
  · obtain ⟨q, hq, haq⟩ := claim_P011L028 a ham
    have hq' : q ∈ lowerBounds RationalsAboveSquareRootTwo := by
      rw [example_1_9a_lowerBounds]
      exact Or.inl hq
    exact (not_le_of_gt haq) (ha.2 hq')
  · have h1 : (1 : ℚ) ∈ lowerBounds RationalsAboveSquareRootTwo := by
      rw [example_1_9a_lowerBounds]
      left
      norm_num [RationalsBelowSquareRootTwo, definition_P011L023]
    have := ha.2 h1
    change a ≤ 0 at ham
    linarith
abbrev RationalsAboveSquareRootTwoHaveNoInfimum := @example_1_9a_noInfimum

def definition_1_9b_open : Set ℚ := Set.Iio 0
abbrev NegativeRationals := @definition_1_9b_open

def definition_1_9b_closed : Set ℚ := Set.Iic 0
abbrev NonpositiveRationals := @definition_1_9b_closed

theorem example_1_9b_open : IsLUB NegativeRationals 0 ∧ (0 : ℚ) ∉ NegativeRationals :=
  ⟨isLUB_Iio, lt_irrefl (0 : ℚ)⟩
abbrev SupremumNeedNotBelongToSet := @example_1_9b_open

theorem example_1_9b_closed : IsLUB NonpositiveRationals 0 ∧ (0 : ℚ) ∈ NonpositiveRationals :=
  ⟨isLUB_Iic, show (0 : ℚ) ≤ 0 from le_rfl⟩
abbrev SupremumCanBelongToSet := @example_1_9b_closed

def definition_1_9c : Set ℚ := Set.range (fun n : ℕ => 1 / ((n : ℚ) + 1))
abbrev PositiveIntegerReciprocals := @definition_1_9c

theorem example_1_9c_supremum :
    IsLUB PositiveIntegerReciprocals 1 ∧ (1 : ℚ) ∈ PositiveIntegerReciprocals := by
  have h1 : (1 : ℚ) ∈ PositiveIntegerReciprocals := ⟨0, by norm_num⟩
  refine ⟨⟨?_, fun _ hb => hb h1⟩, h1⟩
  rintro _ ⟨n, rfl⟩
  have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  exact (div_le_one (by positivity)).2 (by linarith)
abbrev ReciprocalsHaveMaximumOne := @example_1_9c_supremum

theorem example_1_9c_infimum :
    IsGLB PositiveIntegerReciprocals 0 ∧ (0 : ℚ) ∉ PositiveIntegerReciprocals := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨n, rfl⟩
    positivity
  · intro a ha
    by_contra hn
    obtain ⟨n, hlt⟩ := exists_nat_one_div_lt (lt_of_not_ge hn)
    exact (not_le_of_gt hlt) (ha ⟨n, rfl⟩)
  · rintro ⟨n, hn⟩
    dsimp at hn
    have h : (0 : ℚ) < 1 / ((n : ℚ) + 1) := by positivity
    rw [hn] at h
    exact (lt_irrefl _) h
abbrev ReciprocalsHaveUnattainedInfimumZero := @example_1_9c_infimum

def definition_1_10 (α : Type*) [Preorder α] : Prop :=
  ∀ E : Set α, E.Nonempty → BddAbove E → ∃ a, IsLUB E a
abbrev LeastUpperBoundProperty := @definition_1_10

theorem example_1_10 : ¬ LeastUpperBoundProperty ℚ := by
  intro h
  have hn : RationalsBelowSquareRootTwo.Nonempty := ⟨1, by
    norm_num [RationalsBelowSquareRootTwo, definition_P011L023]⟩
  exact example_1_9a_noSupremum (h _ hn example_1_9a_bddAbove)
abbrev RationalsLackLeastUpperBoundProperty := @example_1_10

theorem theorem_1_11 {α : Type*} [LinearOrder α] (h : LeastUpperBoundProperty α)
    {B : Set α} (hne : B.Nonempty) (hb : BddBelow B) :
    ∃ a, IsLUB (lowerBounds B) a ∧ IsGLB B a := by
  obtain ⟨b, hbm⟩ := hne
  have hbounded : BddAbove (lowerBounds B) := ⟨b, fun _ hl => hl hbm⟩
  obtain ⟨a, ha⟩ := h (lowerBounds B) hb hbounded
  exact ⟨a, ha, isLUB_lowerBounds.mp ha⟩
abbrev LeastUpperBoundPropertyGivesGreatestLowerBounds := @theorem_1_11

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter01
