import Kaplansky.SetTheoryAndMetricSpaces.Section4_1.Transforms
import Mathlib.Topology.UniformSpace.Equiv
import Mathlib.Topology.Instances.Nat
import Mathlib.Topology.MetricSpace.Bounded

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section6_1
open Set

theorem diameterNotUniformInvariant :
    let base : MetricSpace ℕ := inferInstance
    ∃ m : MetricSpace ℕ,
      Nonempty (@UniformEquiv ℕ ℕ base.toUniformSpace m.toUniformSpace) ∧
      @Metric.ediam ℕ m.toPseudoEMetricSpace univ ≤ 1 ∧
      @Metric.ediam ℕ base.toPseudoEMetricSpace univ = ⊤ := by
  dsimp only
  let base : MetricSpace ℕ := inferInstance
  have hunbounded : @Metric.ediam ℕ base.toPseudoEMetricSpace univ = ⊤ := Metric.ediam_univ_of_noncompact
  obtain ⟨m, hm⟩ := (@Section4_1.exercise_9 ℕ base).2.2
  have hf : @UniformContinuous ℕ ℕ base.toUniformSpace m.toUniformSpace id := by
    rw [@Metric.uniformContinuous_iff ℕ ℕ base.toPseudoMetricSpace m.toPseudoMetricSpace id]
    intro ε hε
    refine ⟨ε, hε, ?_⟩
    intro x y hxy
    change @dist ℕ m.toDist x y < ε
    rw [hm]
    exact (min_le_left _ _).trans_lt hxy
  have hg : @UniformContinuous ℕ ℕ m.toUniformSpace base.toUniformSpace id := by
    rw [@Metric.uniformContinuous_iff ℕ ℕ m.toPseudoMetricSpace base.toPseudoMetricSpace id]
    intro ε hε
    refine ⟨min ε 1, lt_min hε zero_lt_one, ?_⟩
    intro x y hxy
    rw [hm] at hxy
    have hx : @dist ℕ base.toDist x y < 1 :=
      (min_lt_iff.mp (hxy.trans_le (min_le_right ε 1))).resolve_right (lt_irrefl 1)
    rw [min_eq_left hx.le] at hxy
    exact hxy.trans_le (min_le_left ε 1)
  refine ⟨m, ⟨@UniformEquiv.mk ℕ ℕ base.toUniformSpace m.toUniformSpace (Equiv.refl ℕ) hf hg⟩, ?_, ?_⟩
  · have hd : ∀ x ∈ (univ : Set ℕ), ∀ y ∈ (univ : Set ℕ), @dist ℕ m.toDist x y ≤ 1 := by
      intro x _ y _
      rw [hm]
      exact min_le_right _ _
    simpa using (@Metric.ediam_le_of_forall_dist_le ℕ univ m.toPseudoMetricSpace 1 hd)
  · exact hunbounded
abbrev DiameterNotUniformInvariant := diameterNotUniformInvariant

end Kaplansky.SetTheoryAndMetricSpaces.Section6_1
