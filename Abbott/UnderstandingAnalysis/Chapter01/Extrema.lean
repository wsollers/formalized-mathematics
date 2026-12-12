import Abbott.UnderstandingAnalysis.Chapter01.ReciprocalBounds

/-! Definition 1.3.4 and Example 1.3.5: extrema versus bounds. -/
namespace Abbott.UnderstandingAnalysis.Chapter01

theorem definition_1_3_4_maximum (A : Set ℝ) (a : ℝ) :
    IsGreatest A a ↔ a ∈ A ∧ ∀ x ∈ A, x ≤ a := Iff.rfl
abbrev MaximumDefinition := definition_1_3_4_maximum

theorem definition_1_3_4_minimum (A : Set ℝ) (a : ℝ) :
    IsLeast A a ↔ a ∈ A ∧ ∀ x ∈ A, a ≤ x := Iff.rfl
abbrev MinimumDefinition := definition_1_3_4_minimum

theorem example_1_3_5_open : Set.Ioo (0 : ℝ) 2 = {x : ℝ | 0 < x ∧ x < 2} := rfl
abbrev OpenIntervalZeroTwo := example_1_3_5_open

theorem example_1_3_5_closed : Set.Icc (0 : ℝ) 2 = {x : ℝ | 0 ≤ x ∧ x ≤ 2} := rfl
abbrev ClosedIntervalZeroTwo := example_1_3_5_closed

theorem example_P029L045 :
    BddAbove (Set.Ioo (0 : ℝ) 2) ∧ BddBelow (Set.Ioo (0 : ℝ) 2) ∧
    BddAbove (Set.Icc (0 : ℝ) 2) ∧ BddBelow (Set.Icc (0 : ℝ) 2) := by
  exact ⟨⟨2, fun _ hx => hx.2.le⟩, ⟨0, fun _ hx => hx.1.le⟩,
    ⟨2, fun _ hx => hx.2⟩, ⟨0, fun _ hx => hx.1⟩⟩
abbrev OpenAndClosedIntervalsBounded := example_P029L045

theorem example_P029L046 :
    IsLUB (Set.Ioo (0 : ℝ) 2) 2 ∧ IsLUB (Set.Icc (0 : ℝ) 2) 2 ∧
    sSup (Set.Ioo (0 : ℝ) 2) = 2 ∧ sSup (Set.Icc (0 : ℝ) 2) = 2 := by
  have ho := isLUB_Ioo (by norm_num : (0 : ℝ) < 2)
  have hc := isLUB_Icc (by norm_num : (0 : ℝ) ≤ 2)
  exact ⟨ho, hc, ho.csSup_eq ⟨1, by norm_num⟩, hc.csSup_eq ⟨0, by norm_num⟩⟩
abbrev OpenAndClosedIntervalsSameSupremum := example_P029L046

theorem example_P029L048 : ¬ ∃ a : ℝ, IsGreatest (Set.Ioo (0 : ℝ) 2) a := by
  rintro ⟨a, ha⟩
  have h := ha.isLUB.unique example_P029L046.1
  have hlt := ha.1.2
  linarith
abbrev OpenIntervalHasNoMaximum := example_P029L048

theorem example_P029L047 : IsGreatest (Set.Icc (0 : ℝ) 2) 2 :=
  isGreatest_Icc (by norm_num)
abbrev ClosedIntervalHasMaximum := example_P029L047

theorem theorem_P029L049 (A : Set ℝ) (a : ℝ) (h : IsGreatest A a) :
    IsLUB A a ∧ sSup A = a := ⟨h.isLUB, h.csSup_eq⟩
abbrev MaximumIsSupremum := theorem_P029L049

theorem theorem_P029L052 : ∃ A : Set ℝ,
    A.Nonempty ∧ BddAbove A ∧ BddBelow A ∧
    (∃ s : ℝ, IsLUB A s) ∧ ¬ ∃ a : ℝ, IsGreatest A a := by
  exact ⟨Set.Ioo 0 2, ⟨1, by norm_num⟩, example_P029L045.1,
    example_P029L045.2.1, ⟨2, example_P029L046.1⟩, example_P029L048⟩
abbrev NonemptyBoundedSetWithoutMaximum := theorem_P029L052

end Abbott.UnderstandingAnalysis.Chapter01
