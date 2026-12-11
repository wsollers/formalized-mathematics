import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Tactic.Ring

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section5_1
open Set Filter
open scoped Topology BoundedContinuousFunction
universe u v

theorem theorem_54 {α : Type u} {β : Type v} [TopologicalSpace α] [MetricSpace β]
    {s : ℕ → α → β} {f : α → β} (hs : ∀ n, Continuous (s n))
    (h : TendstoUniformly s f atTop) : Continuous f := h.continuous (Eventually.of_forall hs).frequently
abbrev UniformLimitOfContinuousFunctionsIsContinuous := @theorem_54

theorem theorem_55 (α : Type u) (β : Type v) [TopologicalSpace α] [MetricSpace β]
    [CompleteSpace β] : CompleteSpace (α →ᵇ β) := inferInstance
abbrev BoundedContinuousFunctionSpaceIsComplete := theorem_55

theorem theorem_56 {α : Type u} [MetricSpace α] (a : α) :
    ∃ F : α → (α →ᵇ ℝ), Isometry F ∧ ∀ u x, F u x = dist u x - dist a x := by
  let F : α → (α →ᵇ ℝ) := fun u => BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => dist u x - dist a x)
    ((continuous_const.dist continuous_id).sub (continuous_const.dist continuous_id))
    (dist u a) (fun x => by simpa only [Real.norm_eq_abs] using abs_dist_sub_le u a x)
  refine ⟨F, Isometry.of_dist_eq fun u v => le_antisymm ?_ ?_, fun _ _ => rfl⟩
  · apply (BoundedContinuousFunction.dist_le dist_nonneg).mpr
    intro x
    change |(dist u x - dist a x) - (dist v x - dist a x)| ≤ dist u v
    convert abs_dist_sub_le u v x using 1 <;> congr 1 <;> ring
  · have h := BoundedContinuousFunction.dist_coe_le_dist (f := F u) (g := F v) v
    simpa only [F, BoundedContinuousFunction.coe_ofNormedAddCommGroup, Real.dist_eq,
      dist_self, zero_sub, sub_neg_eq_add, sub_add_cancel, abs_of_nonneg dist_nonneg] using h
abbrev DistanceDifferenceEmbeddingIsIsometric := @theorem_56

theorem theorem_57 (α : Type u) [MetricSpace α] :
    CompleteSpace (UniformSpace.Completion α) ∧
      Isometry ((↑) : α → UniformSpace.Completion α) ∧
      DenseRange ((↑) : α → UniformSpace.Completion α) :=
  ⟨inferInstance, UniformSpace.Completion.coe_isometry, UniformSpace.Completion.denseRange_coe⟩
abbrev EveryMetricSpaceHasCompletion := theorem_57

end Kaplansky.SetTheoryAndMetricSpaces.Section5_1
