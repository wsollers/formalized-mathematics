import Kaplansky.SetTheoryAndMetricSpaces.Section4_3.ClosedExercises
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Separation.GDelta

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section4_3
open Set Filter
open scoped Topology
universe u

theorem exercise_13 (α : Type u) [MetricSpace α]
    (h : ∀ U : Set α, IsOpen U → IsOpen (closure U)) : DiscreteTopology α := by
  classical
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  by_contra hx
  have ha : AccPt x (𝓟 (univ : Set α)) := by
    rw [accPt_principal_iff_nhdsWithin]
    simpa only [Set.sdiff_eq, univ_inter] using
      (show (nhdsWithin x {x}ᶜ).NeBot from
        ⟨fun he => hx ((isOpen_singleton_iff_punctured_nhds x).mpr he)⟩)
  obtain ⟨s, hs, ht, hanti⟩ := (exercise_5 univ x).2 ha
  have hi : Function.Injective s := by
    intro m n he
    exact hanti.injective (congrArg (fun y => dist y x) he)
  let e : ℕ → α := fun n => s (2*n)
  let o : ℕ → α := fun n => s (2*n+1)
  have hem : StrictMono (fun n : ℕ => 2*n) := by intro m n hn; dsimp; omega
  have hom : StrictMono (fun n : ℕ => 2*n+1) := by intro m n hn; dsimp; omega
  have he : Tendsto e atTop (nhds x) := ht.comp hem.tendsto_atTop
  have ho : Tendsto o atTop (nhds x) := ht.comp hom.tendsto_atTop
  have hxe : x ∉ range e := by rintro ⟨n, hn⟩; exact (hs (2*n)).2 hn
  have hxo : x ∉ range o := by rintro ⟨n, hn⟩; exact (hs (2*n+1)).2 hn
  have hd : Disjoint (range e) (range o) := by
    apply disjoint_left.mpr
    rintro y ⟨m, rfl⟩ ⟨n, hn⟩
    have hh := hi hn
    omega
  have hce : closure (range e) ⊆ insert x (range e) :=
    closure_minimal (subset_insert _ _) he.isCompact_insert_range.isClosed
  have hco : closure (range o) ⊆ insert x (range o) :=
    closure_minimal (subset_insert _ _) ho.isCompact_insert_range.isClosed
  have hd₁ : Disjoint (closure (range e)) (range o) := by
    apply disjoint_left.mpr
    intro y hy hz
    rcases hce hy with rfl | hy
    · exact hxo hz
    · exact disjoint_left.mp hd hy hz
  have hd₂ : Disjoint (range e) (closure (range o)) := by
    apply disjoint_left.mpr
    intro y hy hz
    rcases hco hz with rfl | hz
    · exact hxe hy
    · exact disjoint_left.mp hd hy hz
  obtain ⟨U, V, hU, hV, heU, hoV, hdUV⟩ :=
    separatedNhds_iff_disjoint.mpr (completely_normal hd₁ hd₂)
  have hdc : Disjoint (closure U) (closure V) :=
    (hdUV.closure_right hU).closure_left (h V hV)
  apply disjoint_left.mp hdc
  · exact closure_mono heU (mem_closure_of_tendsto he (Eventually.of_forall (mem_range_self)))
  · exact closure_mono hoV (mem_closure_of_tendsto ho (Eventually.of_forall (mem_range_self)))
abbrev OpenClosuresForceDiscrete := @exercise_13

end Kaplansky.SetTheoryAndMetricSpaces.Section4_3
