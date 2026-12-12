import Abbott.UnderstandingAnalysis.Chapter02.Exercises22A

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

theorem definition_P060L022 (a : ℕ+ → ℝ) (A : Set ℝ) :
    (∀ᶠ n in atTop, a n ∈ A) ↔ ∃ N : ℕ+, ∀ n ≥ N, a n ∈ A := eventually_atTop
abbrev EventuallyInASetDefinition := definition_P060L022

theorem definition_P060L024 (a : ℕ+ → ℝ) (A : Set ℝ) :
    (∃ᶠ n in atTop, a n ∈ A) ↔ ∀ N : ℕ+, ∃ n ≥ N, a n ∈ A := frequently_atTop
abbrev FrequentlyInASetDefinition := definition_P060L024

theorem exercise_2_2_7_a : (∃ᶠ n in atTop, AlternatingSigns n ∈ ({1} : Set ℝ)) ∧
    ¬ (∀ᶠ n in atTop, AlternatingSigns n ∈ ({1} : Set ℝ)) := by
  constructor
  · apply frequently_atTop.2
    intro N
    exact ⟨2*N,by change (N:ℕ) ≤ 2*(N:ℕ); omega,by simp [AlternatingSignsEven]⟩
  · intro h
    obtain ⟨N,hN⟩ := eventually_atTop.1 h
    have hh := hN (2*N+1) (by change (N:ℕ) ≤ 2*(N:ℕ)+1; omega)
    norm_num [AlternatingSignsOdd] at hh
abbrev AlternatingSignsAreFrequentlyButNotEventuallyOne := exercise_2_2_7_a

theorem exercise_2_2_7_b (a : ℕ+ → ℝ) (A : Set ℝ)
    (h : ∀ᶠ n in atTop, a n ∈ A) : ∃ᶠ n in atTop, a n ∈ A := h.frequently
abbrev EventuallyImpliesFrequently := exercise_2_2_7_b

theorem exercise_2_2_7_c (a : ℕ+ → ℝ) (L : ℝ) : Tendsto a atTop (𝓝 L) ↔
    ∀ ε>0, ∀ᶠ n in atTop, a n ∈ Metric.ball L ε := by
  simp only [definition_2_2_3,eventually_atTop,Metric.mem_ball,Real.dist_eq]
abbrev ConvergenceMeansEventuallyInEveryNeighborhood := exercise_2_2_7_c

theorem exercise_2_2_7_d (a : ℕ+ → ℝ) (h : {n | a n=2}.Infinite) :
    (∃ᶠ n in atTop, a n ∈ Set.Ioo (19/10) (21/10)) ∧
    ∃ b : ℕ+ → ℝ, {n | b n=2}.Infinite ∧
      ¬ (∀ᶠ n in atTop, b n ∈ Set.Ioo (19/10) (21/10)) := by
  constructor
  · apply frequently_atTop.2
    intro N
    obtain ⟨n,hn,he⟩ := (PositiveInfiniteIffFrequent _).1 h N
    exact ⟨n,hn,by change 19/10 < a n ∧ a n < 21/10; rw [he]; norm_num⟩
  · refine ⟨fun n => 2*AlternatingSigns n,?_,?_⟩
    · apply (PositiveInfiniteIffFrequent _).2
      intro N
      exact ⟨2*N,by change (N:ℕ)≤2*(N:ℕ); omega,by simp [AlternatingSignsEven]⟩
    · intro hh
      obtain ⟨N,hN⟩ := eventually_atTop.1 hh
      have he := hN (2*N+1) (by change (N:ℕ)≤2*(N:ℕ)+1; omega)
      norm_num [AlternatingSignsOdd] at he
abbrev InfinitelyManyTwosForceFrequentButNotEventualNeighborhoodVisits := exercise_2_2_7_d

end Abbott.UnderstandingAnalysis.Chapter02
