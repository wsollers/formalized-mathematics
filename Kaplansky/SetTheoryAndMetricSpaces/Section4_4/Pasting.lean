import Kaplansky.SetTheoryAndMetricSpaces.Section4_1.Definitions
import Kaplansky.SetTheoryAndMetricSpaces.Section4_2.Exercises
import Mathlib.Topology.LocallyFinite

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section4_4
open Set Filter
open scoped Topology
universe u v w

theorem exercise_5 {α : Type u} {β : Type v} [MetricSpace α] [MetricSpace β] (f : α → β) :
    (∀ {ι : Type w} (U : ι → Set α), (∀ i, IsOpen (U i)) → (⋃ i, U i) = univ →
      (∀ i, ContinuousOn f (U i)) → Continuous f) ∧
    (∀ {ι : Type w} [Finite ι] (F : ι → Set α), (∀ i, IsClosed (F i)) → (⋃ i, F i) = univ →
      (∀ i, ContinuousOn f (F i)) → Continuous f) ∧
    (∃ g : ℝ → ℝ, ¬Continuous g ∧ (∀ x, IsClosed ({x} : Set ℝ) ∧ ContinuousOn g {x}) ∧
      (⋃ x : ℝ, ({x} : Set ℝ)) = univ) := by
  refine ⟨fun U hU hcov hf => continuous_of_continuousOn_iUnion_of_isOpen hf hU hcov,
    fun F hF hcov hf => (locallyFinite_of_finite F).continuous hcov hF hf, ?_⟩
  let g : ℝ → ℝ := fun x => if x = 0 then 1 else 0
  refine ⟨g, ?_, fun x => ⟨isClosed_singleton, continuousOn_singleton g x⟩, by ext x; simp only [mem_iUnion, mem_singleton_iff, mem_univ, iff_true]; exact ⟨x, rfl⟩⟩
  intro hg
  have he : g ⁻¹' Ioi (1/2 : ℝ) = {0} := by
    ext x
    by_cases hx : x = 0 <;> norm_num [g, hx]
  exact not_isOpen_singleton (0 : ℝ) (he ▸ isOpen_Ioi.preimage hg)
abbrev OpenAndFiniteClosedPasting := @exercise_5

theorem exercise_6 (α : Type u) [base : MetricSpace α] :
    DiscreteTopology α ↔ ∀ (β : Type u) (m : MetricSpace β) (f : α → β),
      @Continuous α β base.toUniformSpace.toTopologicalSpace m.toUniformSpace.toTopologicalSpace f := by
  constructor
  · intro hd β m f
    exact continuous_of_discreteTopology
  · intro h
    obtain ⟨m, hm⟩ := Section4_1.discreteMetric α
    have hd : @DiscreteTopology α m.toUniformSpace.toTopologicalSpace :=
      @Section4_2.exercise_4 α m hm
    apply (@discreteTopology_iff_isOpen_singleton α base.toUniformSpace.toTopologicalSpace).mpr
    intro x
    have ho : @IsOpen α m.toUniformSpace.toTopologicalSpace {x} :=
      @isOpen_discrete α m.toUniformSpace.toTopologicalSpace hd {x}
    exact (@continuous_def α α base.toUniformSpace.toTopologicalSpace m.toUniformSpace.toTopologicalSpace id).mp (h α m id) {x} ho
abbrev DiscreteIffAllMapsContinuous := @exercise_6

theorem exercise_8 {α : Type u} {β : Type v} {γ : Type w}
    [MetricSpace α] [MetricSpace β] [MetricSpace γ] {f : α → β} {g : β → γ} {x : α}
    (hf : ContinuousAt f x) (hg : ContinuousAt g (f x)) : ContinuousAt (g ∘ f) x := hg.comp hf
abbrev CompositionContinuousAt := @exercise_8

end Kaplansky.SetTheoryAndMetricSpaces.Section4_4
