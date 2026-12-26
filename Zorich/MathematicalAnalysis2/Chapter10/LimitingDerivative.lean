import Zorich.MathematicalAnalysis2.Chapter10.RestrictedIncrement
import Zorich.MathematicalAnalysis2.Chapter10.DifferentialChainRule
import Zorich.MathematicalAnalysis2.Chapter10.ContinuousDifferentiability

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Asymptotics Filter Topology Set

variable {K X Y : Type*} [RCLike K]
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  {U : Set X} {f : X → Y} {a : X} {D : X → continuousLinearSubspace K X Y}
  {L : continuousLinearSubspace K X Y}

-- At an interior point the actual error of the linear approximation
-- agrees locally with the remainder in (10.31). This also permits
-- restriction to a segment with one endpoint outside the initial set.
theorem expansionAlongSet (derivative : definition_10_3_2 U f a L) (S : Set X) :
    ∃ α : X → Y, formula_10_31 S f a L α := by
  obtain ⟨inside, α, expansion⟩ := derivative
  refine ⟨fun h => f (a + h) - f a - L.val h, fun _ _ => (add_sub_cancel _ _).symm, ?_⟩
  have shift : Tendsto (fun h => a + h) (𝓝 0) (𝓝 a) := by
    simpa only [add_zero] using (show Tendsto (fun h : X => h) (𝓝 0) (𝓝 0) from tendsto_id).const_add a
  apply IsLittleO.mono _ nhdsWithin_le_nhds
  apply (remainderLittleONhds inside expansion).congr' _ EventuallyEq.rfl
  filter_upwards [shift.eventually (mem_interior_iff_mem_nhds.mp inside)] with h member
  rw [expansion.1 h member, add_sub_cancel_left]

-- PDF 96:37–41. Supplied solution. Subtract the limiting operator L.
-- For nonzero h the open segment from a to a + h avoids a, so the
-- derivative limit controls the entire supremum in the corollary.
theorem exercise_10_4_3 (neighborhood : U ∈ 𝓝 a) (continuous : ContinuousOn f U)
    (derivative : ∀ y ∈ U \ {a}, definition_10_3_2 (U \ {a}) f y (D y))
    (limit : letI := p093_l09 K X Y; Tendsto D (𝓝[U \ {a}] a) (𝓝 L)) :
    ∃ d : definition_10_3_1 U f a K, differentialAt d = L := by
  letI := p093_l09 K X Y
  apply differentialOfExpansion (α := fun h => f (a + h) - f a - L.val h)
    (mem_interior_iff_mem_nhds.mpr neighborhood)
  refine ⟨fun _ _ => (add_sub_cancel _ _).symm, IsLittleO.of_bound ?_⟩
  intro ε positive
  have close := eventually_nhdsWithin_iff.mp (limit.eventually (Metric.ball_mem_nhds L positive))
  obtain ⟨r, radius, nearby⟩ := Metric.mem_nhds_iff.mp (inter_mem neighborhood close)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (0 : X) radius)] with h admissible small
  rw [Metric.mem_ball, dist_zero_right] at small
  have segment (t : ℝ) (member : t ∈ Icc (0 : ℝ) 1) :
      segmentPoint K a h t ∈ Metric.ball a r := by
    rw [Metric.mem_ball, dist_eq_norm, segmentPoint, add_sub_cancel_left, norm_smul,
      RCLike.norm_ofReal, abs_of_nonneg member.1]
    exact (mul_le_of_le_one_left (norm_nonneg h) member.2).trans_lt small
  have contained : segmentDomain K a h ⊆ U := by
    rintro _ ⟨t, member, rfl⟩
    exact (nearby (segment t member)).1
  have punctured (t : ℝ) (member : t ∈ Ioo (0 : ℝ) 1) :
      segmentPoint K a h t ∈ U \ {a} := by
    refine ⟨contained ⟨t, Ioo_subset_Icc_self member, rfl⟩, ?_⟩
    have scalar : (t : K) ≠ 0 := by
      apply norm_pos_iff.mp
      rw [RCLike.norm_ofReal, abs_of_pos member.1]
      exact member.1
    change a + (t : K) • h ≠ a
    exact fun equal => smul_ne_zero scalar admissible.1 (add_eq_left.mp equal)
  have expansion : segmentExpansion a h f (fun t => D (segmentPoint K a h t)) :=
    fun t member => expansionAlongSet (derivative _ (punctured t member)) _
  have estimate := p092_l43 L _ (continuous.mono contained) expansion
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg positive.le (norm_nonneg _))).mp
  rw [ENNReal.ofReal_mul positive.le]
  apply estimate.trans
  apply mul_le_mul_of_nonneg_right _ bot_le
  apply iSup₂_le
  intro t member
  have error := (nearby (segment t (Ioo_subset_Icc_self member))).2 (punctured t member)
  rw [dist_eq_norm] at error
  let A := D (segmentPoint K a h t) - L
  have finite := (finiteLinearNorm_iff_continuous A.val).mpr A.property
  have realBound : (linearTransformationNorm A.val).toReal ≤ ε := error.le
  simpa only [ENNReal.ofReal_toReal finite.ne] using ENNReal.ofReal_le_ofReal realBound

abbrev DifferentialFromLimitOnPuncturedNeighborhood := @exercise_10_4_3

end
end Zorich.MathematicalAnalysis2.Chapter10
