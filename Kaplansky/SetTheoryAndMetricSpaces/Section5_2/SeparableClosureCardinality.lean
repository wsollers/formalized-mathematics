import Kaplansky.SetTheoryAndMetricSpaces.Section5_1.CompleteMetrics
import Mathlib.Topology.Metrizable.Basic
import Mathlib.SetTheory.Cardinal.Continuum

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section5_2
open Set TopologicalSpace
open scoped Cardinal
universe u

theorem exercise_7 {α : Type u} [MetricSpace α] (A : Set α) [SeparableSpace A] :
    SeparableSpace (closure A) := by
  have h : IsSeparable A := by
    simpa only [Subtype.range_coe] using
      (isSeparable_range (f := (Subtype.val : A → α)) continuous_subtype_val)
  exact h.closure.separableSpace
abbrev SeparableClosure := @exercise_7

theorem exercise_8 :
    ((Cardinal.continuum.{u} = Cardinal.aleph 1) →
      ∀ (α : Type u) [MetricSpace α] [CompleteSpace α], ¬ _root_.Countable α →
        Cardinal.continuum ≤ Cardinal.mk α) ∧
    ((Cardinal.aleph 1 < Cardinal.continuum.{u}) →
      ∃ (α : Type u) (m : MetricSpace α), @CompleteSpace α m.toUniformSpace ∧
        ¬ _root_.Countable α ∧ Cardinal.mk α < Cardinal.continuum) := by
  constructor
  · intro hCH α _ _ hα
    rw [hCH, Cardinal.aleph_one_le_iff]
    exact lt_of_not_ge (fun h => hα (Cardinal.mk_le_aleph0_iff.mp h))
  · intro hCH
    obtain ⟨α, m, hc, he⟩ := Section5_1.exercise_18 (Cardinal.aleph 1)
    refine ⟨α, m, hc, ?_, he ▸ hCH⟩
    intro hα
    have h := Cardinal.mk_le_aleph0_iff.mpr hα
    rw [he] at h
    exact Cardinal.aleph0_lt_aleph_one.not_ge h
abbrev CompleteUncountableCardinalCorrection := exercise_8

end Kaplansky.SetTheoryAndMetricSpaces.Section5_2
