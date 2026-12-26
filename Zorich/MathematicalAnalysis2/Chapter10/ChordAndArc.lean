import Zorich.MathematicalAnalysis2.Chapter10.MaximumSpeed
import Zorich.MathematicalAnalysis2.Chapter10.CurveIncrementComparison
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {f : ℝ → Y} {D : ℝ → continuousLinearSubspace ℝ ℝ Y}

-- PDF 96:36. Supplied interpretation for the smooth path of part (a).
-- The endpoint chord is no longer than the intervening arc, which is
-- bounded by the maximum stretching of the parameter interval of length one.
theorem exercise_10_4_2_c (smooth : continuouslyDifferentiableOnSet (Icc (0 : ℝ) 1) f D) :
    dist (f 1) (f 0) ≤ smoothPathLength f ∧
    ∃ s ∈ Icc (0 : ℝ) 1, smoothPathLength f ≤ continuousLinearNorm ℝ ℝ Y (D s) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, continuousLinearNorm ℝ ℝ Y (D t) ≤ continuousLinearNorm ℝ ℝ Y (D s) := by
  let speed := fun t => ‖(D t).val 1‖
  let arc := fun t => ∫ u in (0 : ℝ)..t, speed u
  have continuous : ContinuousOn speed (Icc (0 : ℝ) 1) :=
    (smoothPathVelocityContinuous smooth).norm
  obtain ⟨integrable, length, _⟩ := exercise_10_4_2_a smooth
  have arcContinuous : ContinuousOn arc (Icc (0 : ℝ) 1) := by
    simpa only [uIcc_of_le zero_le_one] using
      intervalIntegral.continuousOn_primitive_interval' integrable left_mem_uIcc
  have arcDerivative (t : ℝ) (member : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt arc (speed t) t := by
    have localSpeed := continuous.mono Ioo_subset_Icc_self
    apply intervalIntegral.integral_hasDerivAt_right
    · exact (continuous.mono (Icc_subset_Icc_right member.2.le)).intervalIntegrable_of_Icc member.1.le
    · exact localSpeed.stronglyMeasurableAtFilter isOpen_Ioo t member
    exact localSpeed.continuousAt (isOpen_Ioo.mem_nhds member)
  -- With accumulated length as comparison function, the derivative
  -- comparison in Exercise 1 holds with equality.
  have chord := exercise_10_4_1 smooth.continuous arcContinuous
    (fun _ member => (smoothPathVelocity smooth member).differentiableAt)
    (fun t member => (arcDerivative t member).differentiableAt)
    (fun t member => by
      rw [(smoothPathVelocity smooth member).deriv, (arcDerivative t member).deriv])
  obtain ⟨s, member, maximal, upper⟩ := (exercise_10_4_2_b smooth).2
  refine ⟨?_, s, member, upper, maximal⟩
  rw [dist_eq_norm, length]
  simpa only [arc, intervalIntegral.integral_same, sub_zero] using chord

-- On an arbitrary source segment, a common bound M on the tangent
-- stretch bounds the image chord by M times the original chord.
-- The finite-increment theorem only requires continuity at the ends.
omit [NormedSpace ℝ Y] in
theorem imageChordBound {K X : Type*} [RCLike K] [NormedSpace K Y]
    [NormedAddCommGroup X] [NormedSpace K X] {U : Set X} {F : X → Y} {x y : X}
    (domain : IsOpen U) (continuous : ContinuousOn F U)
    (contained : ∀ t ∈ Icc (0 : ℝ) 1, segmentPoint K x (y - x) t ∈ U)
    (d : ∀ t ∈ Ioo (0 : ℝ) 1, definition_10_3_1 U F (segmentPoint K x (y - x) t) K)
    {M : ℝ} (nonnegative : 0 ≤ M)
    (stretch : ∀ t (member : t ∈ Ioo (0 : ℝ) 1),
      continuousLinearNorm K X Y (differentialAt (d t member)) ≤ M) :
    dist (F y) (F x) ≤ M * dist y x := by
  have bound := theorem_10_4_1 domain continuous contained d
  rw [add_sub_cancel] at bound
  rw [dist_eq_norm, dist_eq_norm]
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg nonnegative (norm_nonneg _))).mp
  rw [ENNReal.ofReal_mul nonnegative]
  apply bound.trans
  apply mul_le_mul_of_nonneg_right _ bot_le
  apply iSup₂_le
  intro t member
  let A := differentialAt (d t member)
  have finite := (finiteLinearNorm_iff_continuous A.val).mpr A.property
  have realBound : (linearTransformationNorm A.val).toReal ≤ M := stretch t member
  simpa only [ENNReal.ofReal_toReal finite.ne] using ENNReal.ofReal_le_ofReal realBound

abbrev ChordArcAndMaximumStretch := @exercise_10_4_2_c

end
end Zorich.MathematicalAnalysis2.Chapter10
