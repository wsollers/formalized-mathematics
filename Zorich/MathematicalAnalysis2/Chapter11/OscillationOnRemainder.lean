import Zorich.MathematicalAnalysis2.Chapter11.SmallDiameterSets

namespace Zorich.MathematicalAnalysis2.Chapter11
open Set Metric

variable {n : ℕ} {I : CoordinateInterval n} {ι : Type} {J : ι → CoordinateInterval n}
  {f : I.points → ℝ} {ε : ℝ}

-- PDF 130:15–17. Take K in the relative metric of I, so point
-- oscillations are still computed on the original domain of f.
theorem metricRemainderEstimate {Y : Type*} [MetricSpace Y] {f : I.points → Y} (positive : 0 < ε)
    (cover : oscillationLevel f ε ⊆ ⋃ i, (J i).points)
    (proper : ∀ i, (J i).Nondegenerate) :
    oscillationLevel f ε ⊆ I.points \ remainingPart I J ∧
    (∀ x : I.points, x.val ∈ remainingPart I J → oscillation f x < ENNReal.ofReal ε) ∧
    ∃ δ > 0, ∀ x : I.points, x.val ∈ remainingPart I J →
      ∀ y : I.points, y.val ∈ remainingPart I J →
        dist (WithLp.toLp 2 x.val) (WithLp.toLp 2 y.val) ≤ δ → dist (f x) (f y) < 2 * ε := by
  have inside := cover.trans (coverInsideDoubled J proper)
  have below (x : I.points) (member : x.val ∈ remainingPart I J) :
      oscillation f x < ENNReal.ofReal ε := by
    apply lt_of_not_ge
    intro high
    exact member.2 (inside ⟨x, high, rfl⟩)
  refine ⟨?_, below, ?_⟩
  · rintro _ ⟨x, high, rfl⟩
    exact ⟨x.property, fun member => (below x member).not_ge high⟩
  let K : Set I.points := Subtype.val ⁻¹' remainingPart I J
  letI : CompactSpace I.points := isCompact_iff_compactSpace.mp I.compact
  have compact : IsCompact K :=
    ((compactRemainingPart I J).isClosed.preimage continuous_subtype_val).isCompact
  have twice : 0 < 2 * ε := by positivity
  have slack : ENNReal.ofReal ε < ENNReal.ofReal (2 * ε) :=
    (ENNReal.ofReal_lt_ofReal_iff twice).mpr (by linarith)
  obtain ⟨r, radius, small⟩ := uniformOscillationOnCompactPart compact f
    (fun x member => (below x member).trans slack)
  -- Halving the radius allows equality in the distance hypothesis.
  refine ⟨r / 2, half_pos radius, fun x hx y _ near => ?_⟩
  have comparison : dist x.val y.val ≤ dist (WithLp.toLp 2 x.val) (WithLp.toLp 2 y.val) :=
    (dist_pi_le_iff dist_nonneg).mpr fun i =>
      PiLp.dist_apply_le (WithLp.toLp 2 x.val) (WithLp.toLp 2 y.val) i
  have close : dist x y < r := (comparison.trans near).trans_lt (half_lt_self radius)
  have neighbor : y ∈ ball x r := mem_ball.mpr ((dist_comm y x).trans_lt close)
  have bound := Metric.edist_le_ediam_of_mem (mem_image_of_mem f (mem_ball_self radius))
    (mem_image_of_mem f neighbor)
  have gap := bound.trans_lt (small x hx)
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff twice] at gap
  exact gap

theorem p130_l15 (positive : 0 < ε)
    (cover : oscillationLevel f ε ⊆ ⋃ i, (J i).points)
    (proper : ∀ i, (J i).Nondegenerate) :
    oscillationLevel f ε ⊆ I.points \ remainingPart I J ∧
    (∀ x : I.points, x.val ∈ remainingPart I J → oscillation f x < ENNReal.ofReal ε) ∧
    ∃ δ > 0, ∀ x : I.points, x.val ∈ remainingPart I J →
      ∀ y : I.points, y.val ∈ remainingPart I J →
        dist (WithLp.toLp 2 x.val) (WithLp.toLp 2 y.val) ≤ δ → |f x - f y| < 2 * ε := by
  simpa only [Real.dist_eq] using metricRemainderEstimate positive cover proper

abbrev NearbyValuesOnCompactRemainder := @p130_l15

end Zorich.MathematicalAnalysis2.Chapter11
