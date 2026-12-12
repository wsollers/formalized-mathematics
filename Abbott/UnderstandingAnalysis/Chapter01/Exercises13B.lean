import Abbott.UnderstandingAnalysis.Chapter01.Exercises13A

namespace Abbott.UnderstandingAnalysis.Chapter01

def definition_P032L019 (c : ℝ) (A : Set ℝ) : Set ℝ := (fun a => c * a) '' A
abbrev ScaleSet := definition_P032L019

theorem exercise_1_3_5_a (A : Set ℝ) (hne : A.Nonempty) (hb : BddAbove A)
    (c : ℝ) (hc : 0 ≤ c) : sSup (ScaleSet c A) = c * sSup A := by
  rcases eq_or_lt_of_le hc with hzero | hpos
  · subst c
    obtain ⟨a, ha⟩ := hne
    have he : ScaleSet 0 A = {0} := by
      ext x
      simp only [ScaleSet, definition_P032L019, Set.mem_image, Set.mem_singleton_iff, zero_mul]
      constructor
      · rintro ⟨_, _, h⟩; exact h.symm
      · intro h; exact ⟨a, ha, h.symm⟩
    simp [he]
  · have hs := isLUB_csSup hne hb
    have h : IsLUB (ScaleSet c A) (c * sSup A) := by
      constructor
      · rintro x ⟨a, ha, rfl⟩; exact mul_le_mul_of_nonneg_left (hs.1 ha) hc
      · intro b hbb
        have hh : b / c ∈ upperBounds A := by
          intro a ha
          apply (le_div_iff₀ hpos).2
          simpa [mul_comm] using hbb (show c * a ∈ ScaleSet c A from ⟨a, ha, rfl⟩)
        have := (le_div_iff₀ hpos).1 (hs.2 hh)
        simpa [mul_comm] using this
    exact h.csSup_eq (hne.image _)
abbrev SupremumOfNonnegativeScaling := exercise_1_3_5_a

theorem exercise_1_3_5_b (A : Set ℝ) (hne : A.Nonempty) (hb : BddBelow A)
    (c : ℝ) (hc : c < 0) : sSup (ScaleSet c A) = c * sInf A := by
  have hs := isGLB_csInf hne hb
  have h : IsLUB (ScaleSet c A) (c * sInf A) := by
    constructor
    · rintro x ⟨a, ha, rfl⟩
      exact mul_le_mul_of_nonpos_left (hs.1 ha) hc.le
    · intro b hbb
      have hh : b / c ∈ lowerBounds A := by
        intro a ha
        apply (div_le_iff_of_neg hc).2
        simpa [mul_comm] using hbb (show c * a ∈ ScaleSet c A from ⟨a, ha, rfl⟩)
      have := (div_le_iff_of_neg hc).1 (hs.2 hh)
      simpa [mul_comm] using this
  exact h.csSup_eq (hne.image _)
abbrev SupremumOfNegativeScaling := exercise_1_3_5_b

theorem NegativeScalingNeedsLowerBound :
    BddAbove (Set.Iic (0 : ℝ)) ∧ ¬ BddAbove (ScaleSet (-1) (Set.Iic (0 : ℝ))) := by
  refine ⟨⟨0, fun _ hx => hx⟩, ?_⟩
  rintro ⟨b, hb⟩
  have hx : - (|b| + 1) ∈ Set.Iic (0 : ℝ) := by
    change -(|b| + 1) ≤ 0; linarith [abs_nonneg b]
  have hh := hb (show (-1) * -(|b| + 1) ∈ ScaleSet (-1) (Set.Iic (0 : ℝ)) from ⟨_, hx, rfl⟩)
  nlinarith [le_abs_self b]

def definition_P032L022 (A B : Set ℝ) : Set ℝ := Set.image2 (· + ·) A B
abbrev SumSet := definition_P032L022

theorem exercise_1_3_6_a (A B : Set ℝ) (hba : BddAbove A) (hbb : BddAbove B) :
    sSup A + sSup B ∈ upperBounds (SumSet A B) := by
  rintro x ⟨a, ha, b, hb, rfl⟩
  have := le_csSup hba ha
  have := le_csSup hbb hb
  dsimp
  linarith
abbrev SumOfSupremaIsUpperBound := exercise_1_3_6_a

theorem exercise_1_3_6_b (A B : Set ℝ) (hne : B.Nonempty) (a u : ℝ)
    (ha : a ∈ A) (hu : u ∈ upperBounds (SumSet A B)) : sSup B ≤ u - a := by
  apply csSup_le hne
  intro b hb
  have := hu (show a + b ∈ SumSet A B from ⟨a, ha, b, hb, rfl⟩)
  linarith
abbrev SumUpperBoundControlsSecondSupremum := exercise_1_3_6_b

theorem exercise_1_3_6_c (A B : Set ℝ) (ha : A.Nonempty) (hb : B.Nonempty)
    (hba : BddAbove A) (hbb : BddAbove B) : sSup (SumSet A B) = sSup A + sSup B := by
  have h : IsLUB (SumSet A B) (sSup A + sSup B) := by
    refine ⟨exercise_1_3_6_a A B hba hbb, ?_⟩
    intro u hu
    have hh : sSup A ≤ u - sSup B := by
      apply csSup_le ha
      intro a haa
      have := exercise_1_3_6_b A B hb a u haa hu
      linarith
    linarith
  exact h.csSup_eq (ha.image2 hb)
abbrev SupremumOfSumSet := exercise_1_3_6_c

theorem exercise_1_3_6_d (A B : Set ℝ) (ha : A.Nonempty) (hb : B.Nonempty)
    (hba : BddAbove A) (hbb : BddAbove B) : sSup (SumSet A B) = sSup A + sSup B := by
  have h : IsLUB (SumSet A B) (sSup A + sSup B) := by
    apply (lemma_1_3_8 _ _ (exercise_1_3_6_a A B hba hbb)).2
    intro ε hε
    obtain ⟨a, haa, hal⟩ := (lemma_1_3_8 A _ (isLUB_csSup ha hba).1).1
      (isLUB_csSup ha hba) (ε / 2) (by linarith)
    obtain ⟨b, hbb', hbl⟩ := (lemma_1_3_8 B _ (isLUB_csSup hb hbb).1).1
      (isLUB_csSup hb hbb) (ε / 2) (by linarith)
    exact ⟨a + b, ⟨a, haa, b, hbb', rfl⟩, by linarith⟩
  exact h.csSup_eq (ha.image2 hb)
abbrev SupremumOfSumSetByEpsilon := exercise_1_3_6_d

theorem exercise_1_3_7 (A : Set ℝ) (a : ℝ) (hu : a ∈ upperBounds A) (ha : a ∈ A) :
    a = sSup A := (show IsGreatest A a from ⟨ha, hu⟩).csSup_eq.symm
abbrev UpperBoundInSetEqualsSupremum := exercise_1_3_7

end Abbott.UnderstandingAnalysis.Chapter01
