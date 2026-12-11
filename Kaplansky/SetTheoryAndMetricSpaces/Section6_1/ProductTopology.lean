import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Instances.Nat
import Mathlib.Tactic.NormNum

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section6_1
open Set Filter TopologicalSpace
open scoped Topology
universe u v w

theorem productOpenClosed {α : Type u} {β : Type v} [MetricSpace α] [MetricSpace β] :
    (∀ A : Set α, ∀ B : Set β, IsOpen A → IsOpen B → IsOpen (A ×ˢ B)) ∧
    (∀ A : Set α, ∀ B : Set β, IsClosed A → IsClosed B → IsClosed (A ×ˢ B)) ∧
    (∃ D : Set (ℕ × ℕ), IsOpen D ∧ IsClosed D ∧ ∀ A B : Set ℕ, D ≠ A ×ˢ B) := by
  refine ⟨fun _ _ ha hb => ha.prod hb, fun _ _ ha hb => ha.prod hb, ?_⟩
  let D : Set (ℕ × ℕ) := {p | p.1 = p.2}
  refine ⟨D, isOpen_discrete _, isClosed_discrete _, ?_⟩
  intro A B he
  have h0 : (0, 0) ∈ A ×ˢ B := he ▸ (show (0, 0) ∈ D from rfl)
  have h1 : (1, 1) ∈ A ×ˢ B := he ▸ (show (1, 1) ∈ D from rfl)
  have h01 : (0, 1) ∈ D := he ▸ (show (0, 1) ∈ A ×ˢ B from ⟨h0.1, h1.2⟩)
  exact Nat.zero_ne_one h01
abbrev ProductOpenClosed := @productOpenClosed

theorem productConvergence {α : Type u} {β : Type v} [MetricSpace α] [MetricSpace β]
    (s : ℕ → α × β) (x : α × β) : Tendsto s atTop (nhds x) ↔
      Tendsto (fun n => (s n).1) atTop (nhds x.1) ∧
      Tendsto (fun n => (s n).2) atTop (nhds x.2) := Prod.tendsto_iff s x
abbrev ProductConvergence := @productConvergence

theorem continuousIntoProduct {α : Type u} {β : Type v} {γ : Type w}
    [MetricSpace α] [MetricSpace β] [MetricSpace γ] (f : γ → α × β) :
    Continuous f ↔ Continuous (fun x => (f x).1) ∧ Continuous (fun x => (f x).2) :=
  ⟨fun h => ⟨continuous_fst.comp h, continuous_snd.comp h⟩, fun h => h.1.prodMk h.2⟩
abbrev ContinuousIntoProduct := @continuousIntoProduct

theorem distanceContinuous (α : Type u) [MetricSpace α] :
    Continuous (fun p : α × α => dist p.1 p.2) := continuous_dist
abbrev DistanceContinuous := distanceContinuous

end Kaplansky.SetTheoryAndMetricSpaces.Section6_1

