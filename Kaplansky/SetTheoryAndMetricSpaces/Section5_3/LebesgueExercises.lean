import Kaplansky.SetTheoryAndMetricSpaces.Section5_3.CompactClaims
import Kaplansky.SetTheoryAndMetricSpaces.Section5_1.ReciprocalSpace
import Mathlib.Tactic.Linarith

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section5_3
open Set Filter TopologicalSpace
open scoped Topology
universe u v

theorem exercise_14 :
    ∃ U : range (fun n : ℕ => (1 : ℝ) / (n + 1)) →
        Set (range (fun n : ℕ => (1 : ℝ) / (n + 1))),
      (∀ x, U x = {x}) ∧ (∀ x, IsOpen (U x)) ∧ (⋃ x, U x) = univ ∧
        ¬ ∃ ε, lebesgueNumber U ε := by
  let S := range (fun n : ℕ => (1 : ℝ) / (n + 1))
  letI : DiscreteTopology S := Section5_1.reciprocalSpaceDiscrete
  refine ⟨fun x => {x}, fun _ => rfl, fun _ => isOpen_discrete _, ?_, ?_⟩
  · exact iUnion_of_singleton _
  · rintro ⟨ε, hε, h⟩
    obtain ⟨f, _, _, hn⟩ := Section5_1.alternatingReciprocalMapContinuousNotUniform
    apply hn
    apply Metric.uniformContinuous_iff.mpr
    intro δ hδ
    refine ⟨ε, hε, ?_⟩
    intro x y hxy
    have hdiam : Metric.ediam ({x, y} : Set S) < ENNReal.ofReal ε := by
      rw [Metric.ediam_pair, edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr hxy
    obtain ⟨z, hz⟩ := h {x, y} hdiam
    have hx : x = z := mem_singleton_iff.mp (hz (mem_insert _ _))
    have hy : y = z := mem_singleton_iff.mp (hz (mem_insert_of_mem _ (mem_singleton _)))
    simpa only [hx, hy, dist_self] using hδ
abbrev ReciprocalCoverNoLebesgueNumber := exercise_14

theorem exercise_15 {α : Type u} {β : Type v} [MetricSpace α] [MetricSpace β]
    [CompactSpace α] (f : α → β) (hf : Continuous f) : UniformContinuous f := by
  classical
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  by_cases hn : Nonempty α
  · letI := hn
    let U : α → Set α := fun x => {y | dist (f y) (f x) < ε / 2}
    have ho (x : α) : IsOpen (U x) := isOpen_lt (hf.dist continuous_const) continuous_const
    have hc : (⋃ x, U x) = univ := eq_univ_of_forall (fun x =>
      mem_iUnion.mpr ⟨x, by simp [U, half_pos hε]⟩)
    obtain ⟨δ, hδ, h⟩ := theorem_75 U ho hc
    refine ⟨δ, hδ, ?_⟩
    intro x y hxy
    obtain ⟨z, hz⟩ := h {x, y} (by
      rw [Metric.ediam_pair, edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff hδ).mpr hxy)
    have hx : dist (f x) (f z) < ε / 2 := hz (mem_insert _ _)
    have hy : dist (f y) (f z) < ε / 2 := hz (mem_insert_of_mem _ (mem_singleton _))
    have ht := dist_triangle (f x) (f z) (f y)
    rw [dist_comm (f z) (f y)] at ht
    linarith
  · haveI : IsEmpty α := not_nonempty_iff.mp hn
    exact ⟨1, zero_lt_one, fun x => isEmptyElim x⟩
abbrev UniformContinuityViaLebesgueNumber := @exercise_15

end Kaplansky.SetTheoryAndMetricSpaces.Section5_3
