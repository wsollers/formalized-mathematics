import Tao.Analysis2.Chapter03.CauchySeriesSums

/-! Definition 4.1.1, Example 4.1.2 and the question on convergence at
the center (PDF 79). Every partial sum of positive length is c₀. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Filter Topology

def definition_4_1_1 (a : ℝ) (c : ℕ → ℝ) (n : ℕ) (x : ℝ) := c n * (x-a)^n

abbrev PowerTerm := definition_4_1_1

def definition_4_1_1_formal (a : ℝ) (F : ℕ → ℝ → ℝ) := ∃ c, F = PowerTerm a c

abbrev FormalPowerSeriesAt := definition_4_1_1_formal

theorem example_4_1_2 :
    FormalPowerSeriesAt 2 (fun n x => n.factorial * (x-2)^n) ∧
    ∀ a, ¬ FormalPowerSeriesAt a (fun n x => 2*x*(x-3)^n) := by
  refine ⟨⟨fun n => n.factorial,rfl⟩,?_⟩
  rintro a ⟨c,he⟩
  have h₀ := congrFun (congrFun he 0) 0
  have h₁ := congrFun (congrFun he 0) 1
  norm_num [PowerTerm,definition_4_1_1] at h₀ h₁
  linarith

abbrev FormalFactorialVariableCoefficientExcluded := example_4_1_2

def terms (a : ℝ) (c : ℕ → ℝ) (x : ℝ) := fun n => PowerTerm a c n x

/-- The ordered partial sums include the term indexed by zero. -/
abbrev NumericalSeriesSumsTo (u : ℕ → ℝ) (L : ℝ) :=
  Tendsto (fun N => ∑ i ∈ Finset.range N, u i) atTop (𝓝 L)

private lemma sumSupportedAtZero (u : ℕ → ℝ) (zero : ∀ i, i ≠ 0 → u i = 0) :
    NumericalSeriesSumsTo u (u 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N positive
  exact (Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr positive)
    (fun i _ hi => zero i hi)).symm

theorem p079_l25 (a : ℝ) (c : ℕ → ℝ) :
    NumericalSeriesSumsTo (terms a c a) (c 0) ∧
    Chapter03.AbsolutelyConvergentNumericalSeries (terms a c a) := by
  have vanishes (i : ℕ) (positive : i ≠ 0) : terms a c a i = 0 := by
    simp [terms, PowerTerm, definition_4_1_1, positive]
  have constant : terms a c a 0 = c 0 := by simp [terms, PowerTerm, definition_4_1_1]
  constructor
  · rw [← constant]
    exact sumSupportedAtZero _ vanishes
  · exact ⟨_, sumSupportedAtZero (fun i => |terms a c a i|)
      (fun i hi => by simp [vanishes i hi])⟩

abbrev PowerSeriesAtCenter := p079_l25

end

end Tao.Analysis2.Chapter04
