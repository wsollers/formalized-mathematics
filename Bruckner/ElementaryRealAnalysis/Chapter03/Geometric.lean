import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! §3.1. In this example the first term is already the zeroth power. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset
open scoped Topology

theorem p126_l18 (n : ℕ) :
    ∑ i ∈ range (n + 1), (1 / 2 : ℝ) ^ i = 2 * (1 - 1 / 2 ^ (n + 1)) := by
  rw [geom_sum_eq (show (1 / 2 : ℝ) ≠ 1 by norm_num), div_pow, one_pow]
  ring

abbrev HalvingPartialSum := p126_l18

theorem p125_l19 :
    let s := fun n : ℕ => ∑ i ∈ range (n + 1), (1 / 2 : ℝ) ^ i
    s 0 = 1 ∧ s 1 = 1 + 1 / 2 ∧ s 2 = 1 + 3 / 4 ∧
    s 3 = 1 + 7 / 8 ∧ s 4 = 1 + 15 / 16 := by
  intro s
  simp only [s, p126_l18]
  norm_num

abbrev FirstFiveHalvingSums := p125_l19

theorem figure_3_1 (n : ℕ) :
    (∑ i ∈ range (n + 1), (1 / 2 : ℝ) ^ i) + (1 / 2 : ℝ) ^ n = 2 := by
  have h : 1 / (2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ (n + 1) := by
    rw [div_pow, one_pow]
  rw [p126_l18, h, pow_succ]
  ring

abbrev AreaOfHalvingPartition := figure_3_1

theorem p125_l10 :
    Tendsto (fun n : ℕ => ∑ i ∈ range (n + 1), (1 / 2 : ℝ) ^ i) atTop (𝓝 2) := by
  exact hasSum_geometric_two.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

abbrev HalvingSeriesLimit := p125_l10

theorem p126_l27 :
    Tendsto (fun n : ℕ => 2 * (1 - 1 / (2 : ℝ) ^ (n + 1))) atTop (𝓝 2) := by
  simpa only [p126_l18] using p125_l10

abbrev LimitOfHalvingClosedForm := p126_l27

end Bruckner.ElementaryRealAnalysis.Chapter03
