import Zorich.MathematicalAnalysis2.Chapter11.DiscontinuityLevels
import Zorich.MathematicalAnalysis2.Chapter11.InteriorMeasureZeroCovers

namespace Zorich.MathematicalAnalysis2.Chapter11
open Set Filter Topology Metric Chapter09

variable {Y : Type*} [MetricSpace Y] {n : ℕ} {I : CoordinateInterval n} {f : I.points → Y} {ε : ℝ}

-- PDF 129:41. Supply the closedness argument. If the oscillation
-- at x is small, one relative ball about x has small oscillation.
-- This same open ball is a neighborhood of each of its points.
theorem closedOscillationLevelInInterval (f : I.points → Y) (ε : ℝ) :
    IsClosed {x | ENNReal.ofReal ε ≤ oscillation f x} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x outside
  have small : oscillation f x < ENNReal.ofReal ε := lt_of_not_ge outside
  have eventual := (p049_l09 f x).eventually (gt_mem_nhds small)
  obtain ⟨r, narrow, positive⟩ := (eventual.and self_mem_nhdsWithin).exists
  refine mem_of_superset (ball_mem_nhds x positive) ?_
  intro y member
  have bound : oscillation f y ≤ Metric.ediam (f '' ball x r) :=
    biInf_le Metric.ediam (mem_map.mpr
      (mem_of_superset (isOpen_ball.mem_nhds member) (subset_preimage_image f _)))
  exact (bound.trans_lt narrow).not_ge

theorem compactOscillationLevel (f : I.points → Y) (ε : ℝ) :
    IsCompact (oscillationLevel f ε) := by
  letI : CompactSpace I.points := isCompact_iff_compactSpace.mp I.compact
  exact (closedOscillationLevelInInterval f ε).isCompact.image continuous_subtype_val

-- PDF 129:39–47. Keep the stronger interior cover from the proof
-- of Lemma 3(b). Flat boxes have empty interior, so discarding them
-- preserves the cover and permits the center dilations that follow.
theorem p129_l39 (continuous : AlmostEverywhereOn I.points (ContinuousAt f))
    (positive : 0 < ε) :
    MeasureZero (oscillationLevel f ε) ∧ IsCompact (oscillationLevel f ε) ∧
      ∃ (ι : Type) (_ : Fintype ι) (J : ι → CoordinateInterval n),
        (∀ i, (J i).Nondegenerate) ∧
        oscillationLevel f ε ⊆ (⋃ i, interior (J i).points) ∧
        ∑ i, (J i).volume < ε := by
  classical
  have null : MeasureZero (oscillationLevel f ε) :=
    lemma_11_1_2_c continuous (oscillationLevelSubsetDiscontinuities f positive)
  have compact := compactOscillationLevel f ε
  obtain ⟨κ, finite, boxes, cover, small⟩ := p128_l21 compact null positive
  letI : Fintype κ := finite
  let kept := Finset.univ.filter fun k => (boxes k).Nondegenerate
  have keep (k) : k ∈ kept ↔ (boxes k).Nondegenerate := by simp [kept]
  refine ⟨null, compact, kept, inferInstance, fun k => boxes k.val,
    fun k => (keep k.val).mp k.property, ?_, ?_⟩
  · intro x hx
    obtain ⟨k, inside⟩ := mem_iUnion.mp (cover hx)
    have strict := inside
    rw [CoordinateInterval.interiorPoints] at strict
    have proper : (boxes k).Nondegenerate := fun i => (strict i).1.trans (strict i).2
    exact mem_iUnion.mpr ⟨⟨k, (keep k).mpr proper⟩, inside⟩
  · have estimate : (∑ k ∈ kept, (boxes k).volume) < ε :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ kept)
        (fun k _ _ => (boxes k).volume_nonneg)).trans_lt small
    rw [← Finset.sum_attach kept (fun k => (boxes k).volume)] at estimate
    exact estimate

abbrev FiniteCoverOfCompactOscillationLevel := @p129_l39

end Zorich.MathematicalAnalysis2.Chapter11
