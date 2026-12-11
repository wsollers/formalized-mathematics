import Mathlib.Topology.MetricSpace.Polish
import Mathlib.SetTheory.Cardinal.Basic

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section5_1
open Set
universe u

theorem exercise_16 {α : Type u} [MetricSpace α] [CompleteSpace α]
    (U : Set α) (hU : IsOpen U) :
    ∃ (β : Type u) (m : MetricSpace β), @CompleteSpace β m.toUniformSpace ∧
      Nonempty (@Homeomorph U β inferInstance m.toUniformSpace.toTopologicalSpace) := by
  let V : TopologicalSpace.Opens α := ⟨U, hU⟩
  exact ⟨TopologicalSpace.Opens.CompleteCopy V, inferInstance, inferInstance,
    ⟨{ toEquiv := Equiv.refl U, continuous_toFun := continuous_id, continuous_invFun := continuous_id }⟩⟩
abbrev OpenSubspaceCompletelyMetrizable := @exercise_16

theorem exercise_18 (c : Cardinal.{u}) :
    ∃ (α : Type u) (m : MetricSpace α), @CompleteSpace α m.toUniformSpace ∧ Cardinal.mk α = c := by
  letI : TopologicalSpace c.out := ⊥
  letI : DiscreteTopology c.out := ⟨rfl⟩
  obtain ⟨m, _, hc⟩ := TopologicalSpace.IsCompletelyMetrizableSpace.complete (X := c.out)
  exact ⟨c.out, m, hc, Cardinal.mk_out c⟩
abbrev CompleteSpacesEveryCardinality := exercise_18

end Kaplansky.SetTheoryAndMetricSpaces.Section5_1
