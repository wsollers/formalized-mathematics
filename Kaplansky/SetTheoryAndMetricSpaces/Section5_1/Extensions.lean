import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.Sequences

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section5_1
open Set Filter
open scoped Topology
universe u v w

theorem theorem_51 {α : Type u} {β : Type v} [MetricSpace α] [MetricSpace β]
    {f : α → β} (hf : UniformContinuous f) {s : ℕ → α} (hs : CauchySeq s) :
    CauchySeq (f ∘ s) := hf.comp_cauchySeq hs
abbrev UniformContinuityPreservesCauchySequences := @theorem_51

theorem theorem_52 {α : Type u} {β : Type v} {γ : Type w}
    [MetricSpace α] [MetricSpace β] [MetricSpace γ] [CompleteSpace γ]
    (i : α → β) (hi : Isometry i) (hd : DenseRange i) (f : α → γ) (hf : UniformContinuous f) :
    ∃ g : β → γ, UniformContinuous g ∧ (∀ x, g (i x) = f x) ∧
      (∀ h : β → γ, Continuous h → (∀ x, h (i x) = f x) → h = g) ∧
      (Isometry f → Isometry g) := by
  let di := hi.isUniformInducing.isDenseInducing hd
  let g := di.extend f
  have hg : UniformContinuous g := uniformContinuous_uniformly_extend hi.isUniformInducing hd hf
  have he (x : α) : g (i x) = f x := uniformly_extend_of_ind hi.isUniformInducing hd hf x
  refine ⟨g, hg, he, fun h hc hh => (uniformly_extend_unique hi.isUniformInducing hd hh hc).symm, ?_⟩
  intro hfi
  apply Isometry.of_dist_eq
  intro x y
  have heq : EqOn (fun p : β × β => dist (g p.1) (g p.2)) (fun p : β × β => dist p.1 p.2)
      (range (Prod.map i i)) := by
    rintro _ ⟨⟨a, b⟩, rfl⟩
    simp only [Prod.map_apply, he, hfi.dist_eq, hi.dist_eq]
  exact heq.closure ((hg.continuous.comp continuous_fst).dist (hg.continuous.comp continuous_snd))
    (continuous_fst.dist continuous_snd) ((hd.prodMap hd) (x, y))
abbrev UniformlyContinuousMapExtendsFromDenseSubspace := @theorem_52

theorem theorem_53 {α : Type u} {β : Type v} {γ : Type w}
    [MetricSpace α] [MetricSpace β] [MetricSpace γ] [CompleteSpace β] [CompleteSpace γ]
    (i : α → β) (hi : Isometry i) (hdi : DenseRange i)
    (j : α → γ) (hj : Isometry j) (hdj : DenseRange j) :
    ∃ e : β ≃ᵢ γ, ∀ x, e (i x) = j x := by
  obtain ⟨g, _, he, _, hgis⟩ := theorem_52 i hi hdi j hj.uniformContinuous
  have hgi := hgis hj
  have hr : range j ⊆ range g := by rintro _ ⟨x, rfl⟩; exact ⟨i x, he x⟩
  have hgs : Function.Surjective g := fun y =>
    hgi.isClosedEmbedding.isClosed_range.closure_subset (closure_mono hr (hdj y))
  exact ⟨{ toEquiv := Equiv.ofBijective g ⟨hgi.injective, hgs⟩, isometry_toFun := hgi }, he⟩
abbrev CompletionsAreIsometricOverOriginalSpace := @theorem_53

end Kaplansky.SetTheoryAndMetricSpaces.Section5_1
