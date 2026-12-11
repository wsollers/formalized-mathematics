import Kaplansky.SetTheoryAndMetricSpaces.Section4_3.ClosedSets
import Mathlib.SetTheory.Cardinal.Continuum

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section4_3
open Set Filter
open scoped Topology Cardinal
universe u

theorem exercise_11 {α : Type u} [MetricSpace α] (A : Set α) (hA : A.Countable) :
    Cardinal.mk (closure A) ≤ Cardinal.continuum := by
  classical
  have hs (x : closure A) : ∃ s : ℕ → A,
      Tendsto (fun n => (s n : α)) atTop (nhds (x : α)) := by
    obtain ⟨s, hs, ht⟩ := mem_closure_iff_seq_limit.mp x.property
    exact ⟨fun n => ⟨s n, hs n⟩, ht⟩
  choose f hf using hs
  have hi : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    exact tendsto_nhds_unique (hf x) (he ▸ hf y)
  letI : _root_.Countable A := hA.to_subtype
  calc
    Cardinal.mk (closure A) ≤ Cardinal.mk (ℕ → A) := Cardinal.mk_le_of_injective hi
    _ = Cardinal.mk A ^ Cardinal.aleph0 := by simp
    _ ≤ Cardinal.aleph0 ^ Cardinal.aleph0 := Cardinal.power_le_power_right Cardinal.mk_le_aleph0
    _ = Cardinal.continuum := Cardinal.aleph0_power_aleph0
abbrev CountableClosureCardinality := @exercise_11

end Kaplansky.SetTheoryAndMetricSpaces.Section4_3
