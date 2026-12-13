import Bruckner.ElementaryRealAnalysis.Chapter13.MetricExercisesNotes
import Mathlib.Topology.MetricSpace.Bounded

/-! §13.12.1, PDF 907. The square-root distance in Exercise 13.2.1(c)
is unbounded. The bounded metrics are (d) and (e), as noted in Note 290.
We check uniformities, since the topology alone does not give completeness. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set Filter TopologicalSpace

private theorem sameRealUniformity13 {d : ℝ → ℝ → ℝ} (h : MetricLaws d)
    (hf : ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ x y, |x - y| < δ → d x y < ε)
    (hg : ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ x y, d x y < δ → |x - y| < ε) :
    (metricOfLaws h).toUniformSpace = (inferInstance : UniformSpace ℝ) := by
  apply UniformSpace.ext
  apply Filter.ext
  intro S
  refine (@Metric.uniformity_basis_dist ℝ (metricOfLaws h).toPseudoMetricSpace).mem_iff.trans
    (Iff.trans ?_ (Metric.uniformity_basis_dist (α := ℝ)).mem_iff.symm)
  constructor
  · rintro ⟨ε, hε, hs⟩
    obtain ⟨δ, hδ, hd⟩ := hf ε hε
    refine ⟨δ, hδ, fun p hp => hs ?_⟩
    exact hd p.1 p.2 hp
  · rintro ⟨ε, hε, hs⟩
    obtain ⟨δ, hδ, hd⟩ := hg ε hε
    exact ⟨δ, hδ, fun p hp => hs (hd p.1 p.2 hp)⟩

theorem p907_l25_counterexample :
    (metricOfLaws exercise_13_2_1_c).toUniformSpace = (inferInstance : UniformSpace ℝ) ∧
    ¬ @Bornology.IsBounded ℝ (metricOfLaws exercise_13_2_1_c).toBornology univ := by
  constructor
  · apply sameRealUniformity13 exercise_13_2_1_c
    · intro ε hε
      exact ⟨ε ^ 2, sq_pos_of_pos hε, fun _ _ h => (Real.sqrt_lt' hε).mpr h⟩
    · intro ε hε
      exact ⟨Real.sqrt ε, Real.sqrt_pos.2 hε, fun _ _ h =>
        (Real.sqrt_lt_sqrt_iff_of_pos hε).mp h⟩
  · intro hb
    obtain ⟨C, hC⟩ :=
      (@Metric.isBounded_iff ℝ (metricOfLaws exercise_13_2_1_c).toPseudoMetricSpace univ).mp hb
    have h := @hC ((|C| + 1) ^ 2) (mem_univ _) 0 (mem_univ _)
    change Real.sqrt |(|C| + 1) ^ 2 - 0| ≤ C at h
    rw [sub_zero, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq (by positivity)] at h
    linarith [le_abs_self C]

abbrev SquareRootRealDistanceIsEquivalentButUnbounded := p907_l25_counterexample

theorem p907_l25_corrected (m : MetricSpace ℝ)
    (hm : m = metricOfLaws exercise_13_2_1_d ∨ m = metricOfLaws exercise_13_2_1_e) :
    m.toUniformSpace = (inferInstance : UniformSpace ℝ) ∧
    ∀ S : Set ℝ, @Bornology.IsBounded ℝ m.toBornology S := by
  have hbound : ∀ x y, @dist ℝ m.toDist x y ≤ 1 := by
    rcases hm with rfl | rfl
    · exact fun x y => (note_290_bounded x y).1
    · exact fun x y => (note_290_bounded x y).2
  refine ⟨?_, fun S => (@Metric.isBounded_iff ℝ m.toPseudoMetricSpace S).mpr
    ⟨1, fun x _ y _ => hbound x y⟩⟩
  rcases hm with rfl | rfl
  · apply sameRealUniformity13 exercise_13_2_1_d
    · exact fun ε hε => ⟨ε, hε, fun _ _ h => (min_le_right _ _).trans_lt h⟩
    · intro ε hε
      refine ⟨min 1 ε, lt_min zero_lt_one hε, fun x y h => ?_⟩
      exact lt_of_not_ge fun hn => h.not_ge (min_le_min le_rfl hn)
  · apply sameRealUniformity13 exercise_13_2_1_e
    · exact fun ε hε => ⟨ε, hε, fun x y h => (exercise_13_2_7_le_dist x y).trans_lt h⟩
    · intro ε hε
      exact ⟨ε / (1 + ε), div_pos hε (add_pos zero_lt_one hε), fun x y h =>
        (note_290_increasing.lt_iff_lt (abs_nonneg (x - y)) hε.le).mp h⟩

abbrev BoundedRealDistancesPreserveTheUniformity := p907_l25_corrected

theorem p907_l26 (m : MetricSpace ℝ)
    (hm : m = metricOfLaws exercise_13_2_1_d ∨ m = metricOfLaws exercise_13_2_1_e)
    {S : Set ℝ} (hs : IsClosed S) :
    @IsClosed ℝ m.toUniformSpace.toTopologicalSpace S ∧
    @Bornology.IsBounded ℝ m.toBornology S ∧ @IsComplete ℝ m.toUniformSpace S ∧
    @IsSeparable ℝ m.toUniformSpace.toTopologicalSpace S := by
  obtain ⟨hu, hb⟩ := p907_l25_corrected m hm
  rw [hu]
  exact ⟨hs, hb S, hs.isComplete, IsSeparable.of_separableSpace S⟩

abbrev ClosedRealSetsMeetAllFourConditionsForBoundedMetrics := @p907_l26

theorem p907_l27 (m : MetricSpace ℝ)
    (hm : m = metricOfLaws exercise_13_2_1_d ∨ m = metricOfLaws exercise_13_2_1_e)
    {S : Set ℝ} (hs : IsClosed S) :
    (@IsCompact ℝ m.toUniformSpace.toTopologicalSpace S ↔ IsCompact S) ∧
    (IsCompact S ↔ Bornology.IsBounded S) := by
  rw [(p907_l25_corrected m hm).1]
  exact ⟨Iff.rfl, ⟨IsCompact.isBounded, Metric.isCompact_of_isClosed_isBounded hs⟩⟩

abbrev CompactClosedRealSetsStillRequireUsualBoundedness := @p907_l27

theorem p907_l22 :
    ∃ m : MetricSpace ℝ,
      m.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace ℝ) ∧
      ¬ Bornology.IsBounded (Set.univ : Set ℝ) ∧
      @IsClosed ℝ m.toUniformSpace.toTopologicalSpace univ ∧
      @Bornology.IsBounded ℝ m.toBornology univ ∧ @IsComplete ℝ m.toUniformSpace univ ∧
      @IsSeparable ℝ m.toUniformSpace.toTopologicalSpace univ ∧
      ¬ @IsCompact ℝ m.toUniformSpace.toTopologicalSpace univ := by
  let m := metricOfLaws exercise_13_2_1_d
  have hm : m = metricOfLaws exercise_13_2_1_d ∨ m = metricOfLaws exercise_13_2_1_e := Or.inl rfl
  have hn := NormedSpace.unbounded_univ ℝ ℝ
  obtain ⟨hc, hb, hcomp, hs⟩ := p907_l26 m hm isClosed_univ
  refine ⟨m, note_290_topologies.1, hn, hc, hb, hcomp, hs, fun h => ?_⟩
  exact hn ((p907_l27 m hm isClosed_univ).1.mp h).isBounded

abbrev FourNecessaryCompactnessConditionsAreNotSufficient := p907_l22

end Bruckner.ElementaryRealAnalysis.Chapter13
