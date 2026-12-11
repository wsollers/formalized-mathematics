import Mathlib.Topology.Sequences
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section5_1
open Set Filter
open scoped Topology
universe u

theorem exercise_14 {α : Type u} [MetricSpace α] {s : ℕ → α} {y : α}
    (h : ¬ Tendsto s atTop (nhds y)) :
    ∃ U : Set α, U ∈ nhds y ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, s (φ n) ∉ U := by
  obtain ⟨U, hU, hf⟩ := not_tendsto_iff_exists_frequently_notMem.mp h
  obtain ⟨φ, hφ, hn⟩ := extraction_of_frequently_atTop hf
  exact ⟨U, hU, φ, hφ, hn⟩
abbrev NonconvergentSubsequenceOutsideNeighborhood := @exercise_14

theorem exercise_15 {α : Type u} [MetricSpace α] {s : ℕ → α} {y : α}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (s ∘ φ ∘ ψ) atTop (nhds y)) : Tendsto s atTop (nhds y) := by
  by_contra hn
  obtain ⟨U, hU, φ, hφ, hout⟩ := exercise_14 hn
  obtain ⟨ψ, _, ht⟩ := h φ hφ
  obtain ⟨n, hn⟩ := (ht.eventually hU).exists
  exact hout (ψ n) hn
abbrev SubsequenceCriterionForConvergence := @exercise_15

end Kaplansky.SetTheoryAndMetricSpaces.Section5_1
