import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section5_1
open Set Filter
open scoped Topology BoundedContinuousFunction
universe u v

theorem exercise_1 : CompleteSpace (ℕ →ᵇ ℝ) := inferInstance
abbrev BoundedRealSequencesComplete := exercise_1

theorem exercise_2 {α : Type u} [MetricSpace α] (A : Set α) (hA : Dense A)
    (h : ∀ s : ℕ → A, CauchySeq s → ∃ x : α, Tendsto (fun n => (s n : α)) atTop (nhds x)) :
    CompleteSpace α := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro s hs
  have hex (n : ℕ) := hA.exists_dist_lt (s n) (show 0 < (1 : ℝ) / (n + 1) by positivity)
  choose a ha hd using hex
  let t : ℕ → A := fun n => ⟨a n, ha n⟩
  have hdist : Tendsto (fun n => dist (a n) (s n)) atTop (nhds 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun n => by simpa only [dist_comm] using (hd n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : CauchySeq t := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hs (ε / 3) (by positivity)
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hdist.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity)))
    refine ⟨max N M, fun i hi j hj => ?_⟩
    have h1 := hN i ((le_max_left _ _).trans hi) j ((le_max_left _ _).trans hj)
    have h2 := hM i ((le_max_right _ _).trans hi)
    have h3 := hM j ((le_max_right _ _).trans hj)
    change dist (a i) (a j) < ε
    have hh := dist_triangle4 (a i) (s i) (s j) (a j)
    rw [dist_comm (s j) (a j)] at hh
    linarith
  obtain ⟨x, hx⟩ := h t ht
  exact ⟨x, hx.congr_dist hdist⟩
abbrev DenseCauchyLimitsImplyComplete := @exercise_2

theorem exercise_3 (α : Type u) [MetricSpace α] [IsUltrametricDist α] :
    IsUltrametricDist (UniformSpace.Completion α) := by
  constructor
  intro x y z
  refine UniformSpace.Completion.induction_on₃ x y z
    (isClosed_le (continuous_fst.dist (continuous_snd.comp continuous_snd))
      ((continuous_fst.dist (continuous_fst.comp continuous_snd)).max
        ((continuous_fst.comp continuous_snd).dist (continuous_snd.comp continuous_snd)))) ?_
  intro a b c
  simp only [UniformSpace.Completion.dist_eq]
  exact IsUltrametricDist.dist_triangle_max a b c
abbrev CompletionPreservesUltrametric := exercise_3

theorem exercise_4 {α : Type u} {β : Type v} [MetricSpace α] [CompleteSpace α]
    [MetricSpace β] (e : α ≃ β) (he : Continuous e) (hi : UniformContinuous e.symm) :
    CompleteSpace β := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro s hs
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (hi.comp_cauchySeq hs)
  exact ⟨e x, by simpa only [Function.comp_def, e.apply_symm_apply] using (he.tendsto x).comp hx⟩
abbrev CompleteViaUniformInverse := @exercise_4

end Kaplansky.SetTheoryAndMetricSpaces.Section5_1
