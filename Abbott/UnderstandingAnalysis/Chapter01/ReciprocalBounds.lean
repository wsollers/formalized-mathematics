import Abbott.UnderstandingAnalysis.Chapter01.Completeness

/-! Example 1.3.3: bounds of the positive-natural reciprocals. -/
namespace Abbott.UnderstandingAnalysis.Chapter01

def example_1_3_3 : Set ℝ := Set.range (fun n : ℕ+ => 1 / (n : ℝ))
abbrev PositiveNaturalReciprocals := example_1_3_3

theorem example_P029L028 (n : ℕ+) : 1 / (n : ℝ) ≤ 1 := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast n.pos
  exact (div_le_one (by positivity : (0 : ℝ) < n)).2 hn
abbrev PositiveNaturalReciprocalAtMostOne := example_P029L028

theorem example_P029L025 :
    BddAbove PositiveNaturalReciprocals ∧ BddBelow PositiveNaturalReciprocals := by
  constructor
  · refine ⟨1, ?_⟩
    rintro x ⟨n, rfl⟩
    exact example_P029L028 n
  · refine ⟨0, ?_⟩
    rintro x ⟨n, rfl⟩
    positivity
abbrev PositiveNaturalReciprocalsBounded := example_P029L025

theorem example_P029L026 :
    (3 : ℝ) ∈ upperBounds PositiveNaturalReciprocals ∧
    (2 : ℝ) ∈ upperBounds PositiveNaturalReciprocals ∧
    (3 / 2 : ℝ) ∈ upperBounds PositiveNaturalReciprocals := by
  have h (b : ℝ) (hb : 1 ≤ b) : b ∈ upperBounds PositiveNaturalReciprocals := by
    rintro x ⟨n, rfl⟩
    exact (example_P029L028 n).trans hb
  exact ⟨h 3 (by norm_num), h 2 (by norm_num), h (3 / 2) (by norm_num)⟩
abbrev ReciprocalUpperBoundExamples := example_P029L026

theorem example_P029L030 : (1 : ℝ) ∈ PositiveNaturalReciprocals := by
  exact ⟨1, by norm_num⟩
abbrev OneBelongsToPositiveNaturalReciprocals := example_P029L030

theorem example_P029L027 :
    IsLUB PositiveNaturalReciprocals 1 ∧ sSup PositiveNaturalReciprocals = 1 := by
  have h : IsLUB PositiveNaturalReciprocals 1 := by
    constructor
    · rintro x ⟨n, rfl⟩; exact example_P029L028 n
    · intro b hb; exact hb example_P029L030
  exact ⟨h, (isLUB_csSup ⟨1, example_P029L030⟩ example_P029L025.1).unique h⟩
abbrev PositiveNaturalReciprocalsSupremum := example_P029L027

theorem example_P029L033 :
    IsGLB PositiveNaturalReciprocals 0 ∧ sInf PositiveNaturalReciprocals = 0 := by
  have h : IsGLB PositiveNaturalReciprocals 0 := by
    constructor
    · rintro x ⟨n, rfl⟩; positivity
    · intro b hb
      by_contra! hpos
      obtain ⟨n, hn⟩ := PositiveReciprocalSmall b hpos
      exact (not_lt_of_ge (hb (Set.mem_range_self n))) hn
  exact ⟨h, (isGLB_csInf ⟨1, example_P029L030⟩ example_P029L025.2).unique h⟩
abbrev PositiveNaturalReciprocalsInfimum := example_P029L033

theorem example_P029L034 :
    sSup PositiveNaturalReciprocals ∈ PositiveNaturalReciprocals ∧
    sInf PositiveNaturalReciprocals ∉ PositiveNaturalReciprocals := by
  rw [example_P029L027.2, example_P029L033.2]
  refine ⟨example_P029L030, ?_⟩
  rintro ⟨n, hn⟩
  have hp : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  linarith
abbrev ReciprocalSupremumAttainedButInfimumNotAttained := example_P029L034

end Abbott.UnderstandingAnalysis.Chapter01
