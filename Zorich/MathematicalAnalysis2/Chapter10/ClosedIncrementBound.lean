import Zorich.MathematicalAnalysis2.Chapter10.IncrementBisection
import Zorich.MathematicalAnalysis2.Chapter10.LinearityOfDifferentiation
import Zorich.MathematicalAnalysis2.Chapter10.TransformationBound

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Filter Topology Set
open scoped ENNReal

variable {K X Y : Type*} [RCLike K]
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  {U : Set X} {f : X → Y} {x h : X} {M : ℝ≥0∞}

-- PDF 90:46–50. The parameter is real, also for complex spaces.
def segmentPoint (K : Type*) [RCLike K] [NormedSpace K X] (x h : X) (t : ℝ) : X :=
  x + (t : K) • h

theorem continuousSegmentPoint : Continuous (segmentPoint K x h) :=
  continuous_const.add
    ((show Continuous (fun t : ℝ => (t : K)) from RCLike.continuous_ofReal).smul
      (continuous_const (y := h)))

theorem segmentPointDistance (s t : ℝ) :
    ‖segmentPoint K x h t - segmentPoint K x h s‖ = |t - s| * ‖h‖ := by
  rw [segmentPoint, segmentPoint, add_sub_add_left_eq_sub, ← sub_smul, ← RCLike.ofReal_sub,
    norm_smul, RCLike.norm_ofReal]

-- PDF 92:3–11. The linear term is bounded by (10.28) and the
-- remainder is bounded by ε times the length of the increment.
theorem p092_l03 (d : definition_10_3_1 U f x K)
    (bound : linearTransformationNorm (differentialAt d).val ≤ M) (finite : M ≠ ∞)
    {ε : ℝ} (positive : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ‖f y - f x‖ ≤ (M.toReal + ε) * ‖y - x‖ := by
  obtain ⟨inside, α, expansion⟩ := differentialAt_spec d
  have remainder := eventually_nhdsWithin_iff.mp (expansion.2.bound positive)
  have difference : Tendsto (fun y => y - x) (𝓝 x) (𝓝 0) := by
    simpa only [sub_self] using (show Tendsto (fun y => y) (𝓝 x) (𝓝 x) from tendsto_id).sub_const x
  filter_upwards [mem_interior_iff_mem_nhds.mp inside, difference.eventually remainder]
    with y member small
  by_cases same : y = x
  · simp [same]
  have error := small ⟨sub_ne_zero.mpr same, by rwa [add_sub_cancel]⟩
  have increment := expansion.1 (y - x) (by rwa [add_sub_cancel])
  rw [add_sub_cancel] at increment
  rw [increment, add_mul]
  apply (norm_add_le _ _).trans
  refine add_le_add ?_ error
  have linear := formula_10_28 (differentialAt d).val
    (lt_of_le_of_lt bound (lt_top_iff_ne_top.mpr finite)) (y - x)
  exact linear.trans (mul_le_mul_of_nonneg_right (ENNReal.toReal_mono finite bound) (norm_nonneg _))

-- PDF 91:46–50. Apply (10.49) with M + ε from the outset.
omit [NormedSpace K Y] in
theorem formula_10_49_prime {a b C ε : ℝ} (ordered : a ≤ b)
    (failure : (C + ε) * ((b - a) * ‖h‖) < ‖f (segmentPoint K x h b) - f (segmentPoint K x h a)‖) :
    ∃ z ∈ Icc a b, ∃ w : ℕ → ℝ, Tendsto w atTop (𝓝 z) ∧
      (∀ n, w n ∈ Icc a b) ∧ ∀ n, (C + ε) * ‖segmentPoint K x h (w n) - segmentPoint K x h z‖ <
        ‖f (segmentPoint K x h (w n)) - f (segmentPoint K x h z)‖ :=
  by
    rw [mul_comm (b - a), ← mul_assoc] at failure
    obtain ⟨z, inside, w, limit, members, fails⟩ :=
      formula_10_49 (fun t => f (segmentPoint K x h t)) ((C + ε) * ‖h‖) ordered failure
    refine ⟨z, inside, w, limit, members, fun n => ?_⟩
    rw [segmentPointDistance, mul_comm |w n - z|, ← mul_assoc]
    exact fails n

-- PDF 91:22–27. The differential is required at both endpoints.
theorem formula_10_48 {a b : ℝ} (ordered : a ≤ b)
    (d : ∀ t ∈ Icc a b, definition_10_3_1 U f (segmentPoint K x h t) K)
    (bound : ∀ t (ht : t ∈ Icc a b), linearTransformationNorm (differentialAt (d t ht)).val ≤ M)
    (finite : M ≠ ∞) :
    ‖f (segmentPoint K x h b) - f (segmentPoint K x h a)‖ ≤
      M.toReal * ‖segmentPoint K x h b - segmentPoint K x h a‖ := by
  rw [segmentPointDistance, abs_of_nonneg (sub_nonneg.mpr ordered)]
  have estimate (ε : ℝ) (positive : 0 < ε) :
      ‖f (segmentPoint K x h b) - f (segmentPoint K x h a)‖ ≤
        (M.toReal + ε) * ((b - a) * ‖h‖) := by
    by_contra! failure
    obtain ⟨z, member, w, converges, _, fails⟩ := formula_10_49_prime ordered failure
    have approaching := (continuousSegmentPoint (K := K) (x := x) (h := h)).continuousAt.tendsto.comp
      converges
    obtain ⟨n, contradicts⟩ := (approaching.eventually
      (p092_l03 (d z member) (bound z member) finite positive)).exists
    apply (fails n).not_ge
    exact contradicts
  have limit : Tendsto (fun ε : ℝ => (M.toReal + ε) * ((b - a) * ‖h‖))
      (𝓝[>] 0) (𝓝 (M.toReal * ((b - a) * ‖h‖))) := by
    have approaches : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [add_zero] using (approaches.const_add M.toReal).mul_const ((b - a) * ‖h‖)
  exact ge_of_tendsto limit (eventually_mem_nhdsWithin.mono fun ε pos => estimate ε pos)

abbrev LocalDifferentialIncrementEstimate := @p092_l03
abbrev FailingIncrementsWithSlack := @formula_10_49_prime
abbrev FiniteIncrementOnClosedSegment := @formula_10_48

end
end Zorich.MathematicalAnalysis2.Chapter10
