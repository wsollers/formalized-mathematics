import Abbott.UnderstandingAnalysis.Chapter01.Extrema

namespace Abbott.UnderstandingAnalysis.Chapter01

def example_1_3_6 : Set ℚ := {q | q ^ 2 < 2}
abbrev RationalSquareCut := example_1_3_6

theorem example_P030L008 :
    (2 : ℚ) ∈ upperBounds RationalSquareCut ∧
    (3 / 2 : ℚ) ∈ upperBounds RationalSquareCut := by
  constructor <;> intro q hq <;> change q ^ 2 < 2 at hq <;> nlinarith [sq_nonneg (q - 1)]
abbrev RationalSquareCutUpperBounds := example_P030L008

theorem example_P030L010 :
    (14142 / 10000 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 14143 / 10000 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hp := Real.sqrt_nonneg (2 : ℝ)
  constructor <;> nlinarith
abbrev SquareRootTwoDecimalPrefix := example_P030L010

theorem example_P030L011 :
    (142 / 100 : ℚ) ∈ upperBounds RationalSquareCut ∧
    (1415 / 1000 : ℚ) ∈ upperBounds RationalSquareCut ∧
    (1415 / 1000 : ℚ) < 142 / 100 := by
  refine ⟨?_, ?_, by norm_num⟩ <;> intro q hq <;>
    change q ^ 2 < 2 at hq <;> nlinarith [sq_nonneg (q - 1)]
abbrev SmallerRationalUpperBoundExamples := example_P030L011

theorem example_P030L015 :
    IsLUB ((fun q : ℚ => (q : ℝ)) '' RationalSquareCut) (Real.sqrt 2) := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  constructor
  · rintro x ⟨q, hq, rfl⟩
    have hq' : (q : ℝ) ^ 2 < 2 := by exact_mod_cast hq
    nlinarith
  · intro b hb
    by_contra! hlt
    obtain ⟨q, hq0, hq⟩ := exists_rat_btwn (show max b 0 < Real.sqrt 2 by exact max_lt hlt hp)
    have hqb : b < (q : ℝ) := (le_max_left _ _).trans_lt hq0
    have hqpos : 0 < (q : ℝ) := (le_max_right _ _).trans_lt hq0
    have hmem : q ∈ RationalSquareCut := by
      change q ^ 2 < 2
      have : (q : ℝ) ^ 2 < 2 := by nlinarith
      exact_mod_cast this
    exact (not_lt_of_ge (hb ⟨q, hmem, rfl⟩)) hqb
abbrev RationalSquareCutRealLeastUpperBound := example_P030L015

theorem example_P030L017 :
    sSup ((fun q : ℚ => (q : ℝ)) '' RationalSquareCut) = Real.sqrt 2 ∧
    (sSup ((fun q : ℚ => (q : ℝ)) '' RationalSquareCut)) ^ 2 = 2 ∧
    Irrational (sSup ((fun q : ℚ => (q : ℝ)) '' RationalSquareCut)) := by
  have h := example_P030L015.csSup_eq (show ((fun q : ℚ => (q : ℝ)) '' RationalSquareCut).Nonempty from
    ⟨0, ⟨0, by norm_num [RationalSquareCut, example_1_3_6], by norm_num⟩⟩)
  rw [h]
  exact ⟨rfl, Real.sq_sqrt (by norm_num), by norm_num⟩
abbrev RationalSquareCutSupremumIsIrrational := example_P030L017

theorem example_P030L020 (b : ℚ) (hb : b ∈ upperBounds RationalSquareCut) :
    ∃ c : ℚ, c ∈ upperBounds RationalSquareCut ∧ c < b := by
  have hle : Real.sqrt 2 ≤ (b : ℝ) := example_P030L015.2 (by
    rintro x ⟨q, hq, rfl⟩; change (q : ℝ) ≤ b; exact_mod_cast hb hq)
  have hne : Real.sqrt 2 ≠ (b : ℝ) := (by norm_num : Irrational (Real.sqrt 2)).ne_rat b
  obtain ⟨c, hc, hcb⟩ := exists_rat_btwn (lt_of_le_of_ne hle hne)
  refine ⟨c, ?_, by exact_mod_cast hcb⟩
  intro q hq
  have hqr := example_P030L015.1 (show (q : ℝ) ∈ (fun q : ℚ => (q : ℝ)) '' RationalSquareCut from ⟨q, hq, rfl⟩)
  exact_mod_cast (hqr.trans hc.le)
abbrev EveryRationalUpperBoundCanBeLowered := example_P030L020

theorem example_P030L014 : ¬ ∃ b : ℚ, IsLUB RationalSquareCut b := by
  rintro ⟨b, hb⟩
  obtain ⟨c, hc, hcb⟩ := example_P030L020 b hb.1
  exact (not_lt_of_ge (hb.2 hc)) hcb
abbrev RationalSquareCutHasNoRationalSupremum := example_P030L014

theorem theorem_P029L058 : ∃ A : Set ℚ,
    A.Nonempty ∧ BddAbove A ∧ ¬ ∃ b : ℚ, IsLUB A b :=
  ⟨RationalSquareCut, ⟨0, by norm_num [RationalSquareCut, example_1_3_6]⟩,
    ⟨2, example_P030L008.1⟩, example_P030L014⟩
abbrev RationalsFailLeastUpperBoundCompleteness := theorem_P029L058

def example_1_3_7 (c : ℝ) (A : Set ℝ) : Set ℝ := (fun a => c + a) '' A
abbrev TranslateSet := example_1_3_7

theorem example_P030L029 (A : Set ℝ) (hne : A.Nonempty) (hb : BddAbove A) (c : ℝ) :
    sSup (TranslateSet c A) = c + sSup A := by
  have hs := isLUB_csSup hne hb
  have h : IsLUB (TranslateSet c A) (c + sSup A) := by
    constructor
    · rintro x ⟨a, ha, rfl⟩; have := hs.1 ha; dsimp; linarith
    · intro b hb'
      have hh : b - c ∈ upperBounds A := by
        intro a ha; have := hb' (show c + a ∈ TranslateSet c A from ⟨a, ha, rfl⟩); linarith
      have := hs.2 hh; linarith
  exact h.csSup_eq (hne.image _)
abbrev SupremumOfTranslate := example_P030L029

theorem lemma_1_3_8 (A : Set ℝ) (s : ℝ) (hs : s ∈ upperBounds A) :
    IsLUB A s ↔ ∀ ε > (0 : ℝ), ∃ a ∈ A, s - ε < a := by
  constructor
  · intro h ε hε
    exact (lt_isLUB_iff h).1 (by linarith)
  · intro h
    refine ⟨hs, ?_⟩
    intro b hb
    by_contra! hbs
    obtain ⟨a, ha, hlt⟩ := h (s - b) (by linarith)
    have := hb ha
    linarith
abbrev SupremumApproximationCriterion := lemma_1_3_8

theorem theorem_P031L005 (A : Set ℝ) (s : ℝ) (hs : s ∈ upperBounds A) :
    IsLUB A s ↔ ∀ b < s, b ∉ upperBounds A := by
  constructor
  · intro h b hb hh; exact (not_lt_of_ge (h.2 hh)) hb
  · intro h; exact ⟨hs, fun b hb => le_of_not_gt (fun hlt => h b hlt hb)⟩
abbrev LeastUpperBoundHasNoSmallerUpperBound := theorem_P031L005

theorem theorem_P031L023 (A : Set ℝ) (hne : A.Nonempty) (hb : BddBelow A) :
    ∃ s : ℝ, IsGLB A s := ⟨sInf A, isGLB_csInf hne hb⟩
abbrev RealGreatestLowerBoundCompleteness := theorem_P031L023

end Abbott.UnderstandingAnalysis.Chapter01
