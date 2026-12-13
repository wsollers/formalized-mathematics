import Bruckner.ElementaryRealAnalysis.Chapter13.MetricExercises

/-! Notes 290–291 on Exercises 13.2.1 and 13.2.7. The monotonicity
argument from Note 290 appears before its use in `MetricExercises`. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Filter
open scoped Topology

theorem note_290 :
    (¬ MetricLaws (fun x y : ℝ => |x| + |y|)) ∧
    (¬ MetricLaws (fun x y : ℝ => (x - y) ^ 2)) :=
  ⟨exercise_13_2_1_a, exercise_13_2_1_b⟩

abbrev FirstTwoRealCandidatesFailTheMetricLaws := note_290

theorem note_290_bounded (x y : ℝ) :
    min 1 |x - y| ≤ 1 ∧ |x - y| / (1 + |x - y|) ≤ 1 :=
  ⟨exercise_13_2_8_le_one x y, exercise_13_2_7_le_one x y⟩

abbrev BothModifiedRealDistancesAreBoundedByOne := note_290_bounded

private theorem metricNeighborhood {X : Type*} (m : MetricSpace X) (x : X) (S : Set X) :
    S ∈ @nhds X m.toUniformSpace.toTopologicalSpace x ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ ⦃y : X⦄, @dist X m.toDist y x < ε → y ∈ S := by
  letI : MetricSpace X := m
  exact Metric.mem_nhds_iff (x := x) (s := S)

private theorem realTopologyOfSmallBalls {d : ℝ → ℝ → ℝ} (h : MetricLaws d)
    (hle : ∀ x y, d x y ≤ |x - y|)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x y, d x y < δ → |x - y| < ε) :
    (metricOfLaws h).toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace ℝ) := by
  apply TopologicalSpace.ext_nhds
  intro x
  apply Filter.ext
  intro S
  refine (metricNeighborhood (metricOfLaws h) x S).trans
    (Iff.trans ?_ (metricNeighborhood (inferInstance : MetricSpace ℝ) x S).symm)
  constructor
  · rintro ⟨ε, hε, hs⟩
    refine ⟨ε, hε, ?_⟩
    intro y hy
    exact @hs y (lt_of_le_of_lt (hle y x) hy)
  · rintro ⟨ε, hε, hs⟩
    obtain ⟨δ, hδ, hd⟩ := hsmall ε hε
    refine ⟨δ, hδ, ?_⟩
    intro y hy
    exact @hs y (hd y x hy)

theorem note_290_topologies :
    (metricOfLaws exercise_13_2_1_d).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace ℝ) ∧
    (metricOfLaws exercise_13_2_1_e).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace ℝ) := by
  constructor
  · apply realTopologyOfSmallBalls exercise_13_2_1_d (fun _ _ => min_le_right _ _)
    intro ε hε
    refine ⟨min 1 ε, lt_min zero_lt_one hε, ?_⟩
    intro x y h
    by_contra hn
    exact (not_le.mpr h) (min_le_min le_rfl (le_of_not_gt hn))
  · apply realTopologyOfSmallBalls exercise_13_2_1_e (fun x y => exercise_13_2_7_le_dist x y)
    intro ε hε
    refine ⟨ε / (1 + ε), div_pos hε (add_pos zero_lt_one hε), ?_⟩
    intro x y h
    exact (note_290_increasing.lt_iff_lt (abs_nonneg (x - y)) hε.le).mp h

abbrev BothModifiedMetricsInduceTheUsualRealTopology := note_290_topologies

theorem note_290_open (S : Set ℝ) :
    (@IsOpen ℝ (metricOfLaws exercise_13_2_1_d).toUniformSpace.toTopologicalSpace S ↔ IsOpen S) ∧
    (@IsOpen ℝ (metricOfLaws exercise_13_2_1_e).toUniformSpace.toTopologicalSpace S ↔ IsOpen S) := by
  rw [note_290_topologies.1, note_290_topologies.2]
  exact ⟨Iff.rfl, Iff.rfl⟩

abbrev BoundedRealMetricsPreserveOpenSets := note_290_open

theorem note_290_closed (S : Set ℝ) :
    (@IsClosed ℝ (metricOfLaws exercise_13_2_1_d).toUniformSpace.toTopologicalSpace S ↔ IsClosed S) ∧
    (@IsClosed ℝ (metricOfLaws exercise_13_2_1_e).toUniformSpace.toTopologicalSpace S ↔ IsClosed S) := by
  rw [note_290_topologies.1, note_290_topologies.2]
  exact ⟨Iff.rfl, Iff.rfl⟩

abbrev BoundedRealMetricsPreserveClosedSets := note_290_closed

theorem note_290_sequences (u : ℕ → ℝ) (x : ℝ) :
    (Tendsto u atTop (@nhds ℝ (metricOfLaws exercise_13_2_1_d).toUniformSpace.toTopologicalSpace x) ↔
      Tendsto u atTop (𝓝 x)) ∧
    (Tendsto u atTop (@nhds ℝ (metricOfLaws exercise_13_2_1_e).toUniformSpace.toTopologicalSpace x) ↔
      Tendsto u atTop (𝓝 x)) := by
  rw [note_290_topologies.1, note_290_topologies.2]
  exact ⟨Iff.rfl, Iff.rfl⟩

abbrev BoundedRealMetricsPreserveEverySequenceLimit := note_290_sequences

theorem note_290_discrete :
    (∀ x y : ℝ, x ≠ y → @dist ℝ (metricOfLaws exercise_13_2_1_f).toDist x y = 1) ∧
    @DiscreteTopology ℝ (metricOfLaws exercise_13_2_1_f).toUniformSpace.toTopologicalSpace := by
  have unit (x y : ℝ) (h : x ≠ y) :
      @dist ℝ (metricOfLaws exercise_13_2_1_f).toDist x y = 1 := by
    change (if x = y then (0 : ℝ) else 1) = 1
    exact if_neg h
  refine ⟨unit, @DiscreteTopology.of_forall_le_dist ℝ
    (metricOfLaws exercise_13_2_1_f).toPseudoMetricSpace 1 zero_lt_one ?_⟩
  intro x y h
  exact (unit x y h).ge

abbrev ZeroOneRealDistanceInducesTheDiscreteTopology := note_290_discrete

theorem note_291 :
    (fun x y : ℝ => dist x y / (1 + dist x y)) =
      (fun x y : ℝ => |x - y| / (1 + |x - y|)) := by
  funext x y
  rw [Real.dist_eq]

abbrev FractionalMetricSpecializesToTheRealExample := note_291

end Bruckner.ElementaryRealAnalysis.Chapter13
