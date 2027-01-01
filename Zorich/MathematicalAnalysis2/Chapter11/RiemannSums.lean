import Zorich.MathematicalAnalysis2.Chapter11.PartitionMesh

namespace Zorich.MathematicalAnalysis2.Chapter11
open Set Filter Topology
noncomputable section

variable {n : ℕ} {I : CoordinateInterval n}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- Each distinguished point is in the original interval. This
-- allows f to be defined only on I, as in the printed statement.
def TaggedPartition.point (Q : TaggedPartition I) (j : Q.partition.Index) : I.points :=
  ⟨Q.tag j, Q.partition.cellSubset j (Q.member j)⟩

-- PDF 125:26–33, 42–44. Use real scalar multiplication so the
-- same sum applies to all the target spaces in the footnote.
def definition_11_1_6 (f : I.points → E) (Q : TaggedPartition I) : E :=
  ∑ j : Q.partition.Index, (Q.partition.cell j).volume • f (Q.point j)

abbrev RiemannSum := @definition_11_1_6

theorem realRiemannSum (f : I.points → ℝ) (Q : TaggedPartition I) :
    RiemannSum f Q = ∑ j : Q.partition.Index, f (Q.point j) * (Q.partition.cell j).volume := by
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

-- PDF 125:34–41. State that A is the limit. The definition does
-- not assign a value to a function for which the limit fails.
def definition_11_1_7 (f : I.points → E) (A : E) : Prop :=
  Tendsto (RiemannSum f) (PartitionMeshBasis I).filter (𝓝 A)

abbrev HasRiemannIntegral := @definition_11_1_7

-- The mesh base is nontrivial by the construction of fine
-- partitions, so a function can have at most one integral.
theorem HasRiemannIntegral.unique {f : I.points → E} {A B : E}
    (first : HasRiemannIntegral f A) (second : HasRiemannIntegral f B) : A = B := by
  letI : NeBot (PartitionMeshBasis I).filter := p125_l24 I
  exact tendsto_nhds_unique first second

-- PDF 125:42–44. The meaning of the limit in an arbitrary normed
-- space is a single mesh bound that works for every choice of tags.
theorem p125_l42 (f : I.points → E) (A : E) :
    HasRiemannIntegral f A ↔
      ∀ ε > 0, ∃ d > 0, ∀ Q : TaggedPartition I, Q.partition.mesh < d →
        ‖RiemannSum f Q - A‖ < ε := by
  unfold HasRiemannIntegral definition_11_1_7
  rw [Metric.tendsto_nhds]
  simp only [dist_eq_norm]
  constructor
  · intro limit ε positive
    obtain ⟨_, ⟨d, radius, rfl⟩, bound⟩ :=
      (PartitionMeshBasis I).mem_filter_iff.mp (limit ε positive)
    exact ⟨d, radius, fun _ fine => bound fine⟩
  · intro estimate ε positive
    obtain ⟨d, radius, bound⟩ := estimate ε positive
    exact (PartitionMeshBasis I).mem_filter_iff.mpr
      ⟨_, ⟨d, radius, rfl⟩, fun Q fine => bound Q fine⟩

abbrev NormedSpaceRiemannIntegralCriterion := @p125_l42

end
end Zorich.MathematicalAnalysis2.Chapter11
