import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Sequences
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.UrysohnsLemma
import Lean.Elab.Tactic.Omega

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section4_4
open Set Filter
open scoped Topology
universe u v

theorem exercise_1 {α : Type u} {β : Type v} [MetricSpace α] [MetricSpace β] (f : α → β) :
    Continuous f ↔ ∀ s : ℕ → α, (∃ x, Tendsto s atTop (nhds x)) →
      ∃ y, Tendsto (f ∘ s) atTop (nhds y) := by
  constructor
  · rintro hf s ⟨x, hx⟩
    exact ⟨f x, hf.continuousAt.tendsto.comp hx⟩
  · intro h
    apply continuous_iff_seqContinuous.mpr
    intro s x hs
    let t : ℕ → α := fun n => if n % 2 = 0 then s (n/2) else x
    have hd : Tendsto (fun n : ℕ => n/2) atTop atTop := by
      apply tendsto_atTop.mpr
      intro n
      exact eventually_atTop.mpr ⟨2*n, fun m hm => by omega⟩
    have ht : Tendsto t atTop (nhds x) := (hs.comp hd).if' tendsto_const_nhds
    obtain ⟨y, hy⟩ := h t ⟨x, ht⟩
    have he : StrictMono (fun n : ℕ => 2*n) := by intro m n hn; dsimp; omega
    have ho : StrictMono (fun n : ℕ => 2*n+1) := by intro m n hn; dsimp; omega
    have hye : Tendsto (f ∘ s) atTop (nhds y) := by
      simpa [t, Function.comp_def] using hy.comp he.tendsto_atTop
    have hyo : Tendsto (fun _ : ℕ => f x) atTop (nhds y) := by
      simpa [t, Function.comp_def, Nat.add_mod] using hy.comp ho.tendsto_atTop
    have hxy : f x = y := tendsto_nhds_unique tendsto_const_nhds hyo
    simpa only [hxy] using hye
abbrev ContinuityPreservesConvergentSequences := @exercise_1

theorem exercise_2 {α : Type u} [MetricSpace α] (u : α) :
    Continuous (fun x => dist u x) := continuous_const.dist continuous_id
abbrev DistanceFromPointContinuous := @exercise_2

theorem exercise_3 {α : Type u} [MetricSpace α] (A : Set α) (_hA : A.Nonempty) :
    Continuous (fun x => Metric.infDist x A) := Metric.continuous_infDist_pt A
abbrev DistanceFromNonemptySetContinuous := @exercise_3

theorem exercise_4 {α : Type u} [MetricSpace α] {A : Set α} (hA : IsClosed A) {y : α} (hy : y ∉ A) :
    ∃ f : α → ℝ, Continuous f ∧ (∀ x ∈ A, f x = 0) ∧ f y ≠ 0 := by
  obtain ⟨f, hfA, hfy, _⟩ := exists_continuous_zero_one_of_isClosed hA isClosed_singleton
    (disjoint_singleton_right.mpr hy)
  exact ⟨f, f.continuous, hfA, by simp [hfy (mem_singleton y)]⟩
abbrev SeparateClosedSetAndPoint := @exercise_4

end Kaplansky.SetTheoryAndMetricSpaces.Section4_4
