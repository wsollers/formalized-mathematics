import Zorich.MathematicalAnalysis2.Chapter10.ClosedIncrementBound
import Mathlib.Topology.Instances.ENNReal.Lemmas

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Filter Topology Set
open scoped ENNReal

variable {K X Y : Type*} [RCLike K]
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  {U : Set X} {f : X → Y} {x h : X} {S : Set ℝ}

-- Use the supremum of §10.2, allowing a derivative unbounded on
-- the parameter interval. Even a bounded interval need not give
-- a finite supremum of the derivative norms.
def segmentDerivativeSup (d : ∀ t ∈ S, definition_10_3_1 U f (segmentPoint K x h t) K) :
    ℝ≥0∞ :=
  ⨆ (t : ℝ) (member : t ∈ S), linearTransformationNorm (differentialAt (d t member)).val

-- PDF 91:9–13. Estimate on a closed subinterval using its own supremum.
theorem formula_10_47 {a b : ℝ} (ordered : a ≤ b)
    (d : ∀ t ∈ Icc a b, definition_10_3_1 U f (segmentPoint K x h t) K) :
    ENNReal.ofReal ‖f (segmentPoint K x h b) - f (segmentPoint K x h a)‖ ≤
      segmentDerivativeSup d * ENNReal.ofReal ‖segmentPoint K x h b - segmentPoint K x h a‖ := by
  by_cases infinite : segmentDerivativeSup d = ∞
  · by_cases same : segmentPoint K x h b = segmentPoint K x h a
    · simp [same]
    · rw [infinite, ENNReal.top_mul (ENNReal.ofReal_pos.mpr
        (norm_pos_iff.mpr (sub_ne_zero.mpr same))).ne']
      exact le_top
  have finite : segmentDerivativeSup d ≠ ∞ := infinite
  have bound := formula_10_48 ordered d (M := segmentDerivativeSup d)
    (fun t member => le_iSup₂_of_le t member le_rfl) finite
  have estimate := ENNReal.ofReal_le_ofReal bound
  rwa [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal finite] at estimate

-- PDF 91:13–20. Restricting the parameter can only decrease the supremum.
theorem p091_l13 (d : ∀ t ∈ S, definition_10_3_1 U f (segmentPoint K x h t) K)
    {T : Set ℝ} (subset : T ⊆ S) :
    segmentDerivativeSup (S := T) (fun t member => d t (subset member)) ≤
      segmentDerivativeSup d := by
  exact iSup₂_le fun t member => le_iSup₂_of_le t (subset member) le_rfl

-- PDF 90:43–91:8. Apply (10.47) between parameters t and 1 − t and
-- use continuity at the endpoints as t tends to zero from the right.
theorem theorem_10_4_1 (domain : IsOpen U) (continuous : ContinuousOn f U)
    (contained : ∀ t ∈ Icc (0 : ℝ) 1, segmentPoint K x h t ∈ U)
    (d : ∀ t ∈ Ioo (0 : ℝ) 1, definition_10_3_1 U f (segmentPoint K x h t) K) :
    ENNReal.ofReal ‖f (x + h) - f x‖ ≤ segmentDerivativeSup d * ENNReal.ofReal ‖h‖ := by
  by_cases zero : h = 0
  · simp [zero]
  let line := segmentPoint K x h
  have start : line 0 = x := by simp [line, segmentPoint]
  have finish : line 1 = x + h := by simp [line, segmentPoint]
  have path : Continuous line := continuousSegmentPoint
  have source : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have target : Tendsto (fun t : ℝ => 1 - t) (𝓝[>] 0) (𝓝 1) := by
    simpa only [sub_zero] using source.const_sub 1
  have left : Tendsto line (𝓝[>] 0) (𝓝 x) := start ▸ path.continuousAt.tendsto.comp source
  have right : Tendsto (fun t => line (1 - t)) (𝓝[>] 0) (𝓝 (x + h)) :=
    finish ▸ path.continuousAt.tendsto.comp target
  have atLeft : ContinuousAt f x :=
    continuous.continuousAt (domain.mem_nhds (start ▸ contained 0 (left_mem_Icc.mpr zero_le_one)))
  have atRight : ContinuousAt f (x + h) :=
    continuous.continuousAt (domain.mem_nhds (finish ▸ contained 1 (right_mem_Icc.mpr zero_le_one)))
  have increment := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    ((atRight.tendsto.comp right).sub (atLeft.tendsto.comp left)).norm
  have distance := (right.sub left).norm
  rw [add_sub_cancel_left] at distance
  have scaled := ENNReal.Tendsto.const_mul
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp distance)
    (a := segmentDerivativeSup d) (Or.inl (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr zero)).ne')
  apply le_of_tendsto_of_tendsto increment scaled
  filter_upwards [self_mem_nhdsWithin, source.eventually (Iio_mem_nhds
    (by norm_num : (0 : ℝ) < 1/2))] with t pos small
  change 0 < t at pos
  change t < 1/2 at small
  have subset : Icc t (1-t) ⊆ Ioo (0 : ℝ) 1 :=
    fun _ member => ⟨pos.trans_le member.1, member.2.trans_lt (by linarith)⟩
  exact (formula_10_47 (by linarith : t ≤ 1-t) (fun u member => d u (subset member))).trans
    (mul_le_mul_of_nonneg_right (p091_l13 d subset) bot_le)

-- Formula (10.46) is the conclusion of Theorem 1.
abbrev formula_10_46 := @theorem_10_4_1
abbrev OpenSegmentIncrementEstimate := @formula_10_46
abbrev FiniteIncrementTheorem := @theorem_10_4_1
abbrev ClosedSubintervalEstimate := @formula_10_47
abbrev DerivativeSupremumOnSubinterval := @p091_l13

end
end Zorich.MathematicalAnalysis2.Chapter10
