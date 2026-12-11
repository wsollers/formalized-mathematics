import Kaplansky.SetTheoryAndMetricSpaces.Section4_1.Transforms
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.MetricSpace.Bounded

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section4_4
open Set
universe u

theorem exercise_9 (α : Type u) [base : MetricSpace α] :
    ∃ m : MetricSpace α,
      Nonempty (@Homeomorph α α base.toUniformSpace.toTopologicalSpace m.toUniformSpace.toTopologicalSpace) ∧
      @Metric.ediam α m.toPseudoEMetricSpace univ ≤ 1 := by
  obtain ⟨m, hm⟩ := (@Section4_1.exercise_9 α base).2.2
  have hf : @Continuous α α base.toUniformSpace.toTopologicalSpace m.toUniformSpace.toTopologicalSpace id := by
    rw [@Metric.continuous_iff α α base.toPseudoMetricSpace m.toPseudoMetricSpace id]
    intro x ε hε
    refine ⟨ε, hε, fun y hy => ?_⟩
    change @dist α m.toDist y x < ε
    rw [hm]
    exact (min_le_left _ _).trans_lt hy
  have hg : @Continuous α α m.toUniformSpace.toTopologicalSpace base.toUniformSpace.toTopologicalSpace id := by
    rw [@Metric.continuous_iff α α m.toPseudoMetricSpace base.toPseudoMetricSpace id]
    intro x ε hε
    refine ⟨min ε 1, lt_min hε (by norm_num), fun y hy => ?_⟩
    rw [hm] at hy
    change @dist α base.toDist y x < ε
    rcases lt_of_lt_of_le hy (min_le_right ε 1) with hh
    have hxy : @dist α base.toDist y x < 1 := (min_lt_iff.mp hh).resolve_right (lt_irrefl 1)
    rw [min_eq_left hxy.le] at hy
    exact hy.trans_le (min_le_left ε 1)
  refine ⟨m, ⟨@Homeomorph.mk α α base.toUniformSpace.toTopologicalSpace m.toUniformSpace.toTopologicalSpace (Equiv.refl α) hf hg⟩, ?_⟩
  have hd : ∀ x ∈ (univ : Set α), ∀ y ∈ (univ : Set α), @dist α m.toDist x y ≤ 1 := by
    intro x _ y _
    rw [hm]
    exact min_le_right _ _
  simpa using (@Metric.ediam_le_of_forall_dist_le α univ m.toPseudoMetricSpace 1 hd)
abbrev BoundedHomeomorphicMetric := @exercise_9

end Kaplansky.SetTheoryAndMetricSpaces.Section4_4
