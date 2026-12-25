import Zorich.MathematicalAnalysis2.Chapter10.FiniteIncrementTheorem

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Filter Topology Set
open scoped ENNReal

variable {K X Y : Type*} [RCLike K]
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  {f : X → Y} {x h : X}

def segmentDomain (K : Type*) [RCLike K] [NormedSpace K X] (x h : X) : Set X :=
  segmentPoint K x h '' Icc (0 : ℝ) 1

-- Use (10.31) only for increments staying on the segment. The linear
-- part on its direction is fixed, but extensions off the line can vary.
def segmentExpansion (x h : X) (f : X → Y) (L : ℝ → continuousLinearSubspace K X Y) : Prop :=
  ∀ t ∈ Ioo (0 : ℝ) 1, ∃ α : X → Y,
    formula_10_31 (segmentDomain K x h) f (segmentPoint K x h t) (L t) α

-- The estimates at the bisection point require only values on the
-- original segment, including when its interior in X is empty.
private theorem withinSegmentBound {L : ℝ → continuousLinearSubspace K X Y}
    (expansion : segmentExpansion x h f L) {t : ℝ} (inside : t ∈ Ioo (0 : ℝ) 1)
    {M : ℝ≥0∞} (bound : linearTransformationNorm (L t).val ≤ M) (finite : M ≠ ∞)
    {ε : ℝ} (positive : 0 < ε) :
    ∀ᶠ y in 𝓝 (segmentPoint K x h t), y ∈ segmentDomain K x h →
      ‖f y - f (segmentPoint K x h t)‖ ≤ (M.toReal + ε) * ‖y - segmentPoint K x h t‖ := by
  let z := segmentPoint K x h t
  obtain ⟨α, equation, small⟩ := expansion t inside
  have remainder := eventually_nhdsWithin_iff.mp (small.bound positive)
  have difference : Tendsto (fun y => y - z) (𝓝 z) (𝓝 0) := by
    simpa only [sub_self] using (show Tendsto (fun y => y) (𝓝 z) (𝓝 z) from tendsto_id).sub_const z
  filter_upwards [difference.eventually remainder] with y estimate member
  by_cases same : y = z
  · simp [same, z]
  have error := estimate ⟨sub_ne_zero.mpr same, by simpa only [z, add_sub_cancel] using member⟩
  have increment := equation (y - z) (by simpa only [z, add_sub_cancel] using member)
  change f (z + (y - z)) - f z = _ at increment
  rw [add_sub_cancel] at increment
  rw [increment, add_mul]
  apply (norm_add_le _ _).trans
  refine add_le_add ?_ error
  have linear := formula_10_28 (L t).val
    (lt_of_le_of_lt bound (lt_top_iff_ne_top.mpr finite)) (y - z)
  exact linear.trans (mul_le_mul_of_nonneg_right (ENNReal.toReal_mono finite bound) (norm_nonneg _))

-- PDF 92:38–42. Repeat the bisection on [ε,1−ε], using the same
-- ε as in (10.49′), then pass to the endpoints within the segment.
theorem p092_l38 (L : ℝ → continuousLinearSubspace K X Y)
    (continuous : ContinuousOn f (segmentDomain K x h)) (expansion : segmentExpansion x h f L) :
    ENNReal.ofReal ‖f (x + h) - f x‖ ≤
      (⨆ t ∈ Ioo (0 : ℝ) 1, linearTransformationNorm (L t).val) * ENNReal.ofReal ‖h‖ := by
  let M := ⨆ t ∈ Ioo (0 : ℝ) 1, linearTransformationNorm (L t).val
  by_cases zero : h = 0
  · simp [zero]
  by_cases infinite : M = ∞
  · change _ ≤ M * _
    rw [infinite, ENNReal.top_mul (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr zero)).ne']
    exact le_top
  let line := segmentPoint K x h
  have start : line 0 = x := by simp [line, segmentPoint]
  have finish : line 1 = x + h := by simp [line, segmentPoint]
  have path : ContinuousOn (f ∘ line) (Icc (0 : ℝ) 1) :=
    continuous.comp continuousSegmentPoint.continuousOn (fun t member => ⟨t, member, rfl⟩)
  have source : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have target : Tendsto (fun ε : ℝ => 1 - ε) (𝓝[>] 0) (𝓝 1) := by
    simpa only [sub_zero] using source.const_sub 1
  have near : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < 1/2 :=
    Eventually.and self_mem_nhdsWithin (source.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1/2)))
  have left := (path 0 (left_mem_Icc.mpr zero_le_one)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨source, near.mono (fun ε small => by
      constructor <;> linarith [small.1, small.2])⟩)
  have right := (path 1 (right_mem_Icc.mpr zero_le_one)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨target, near.mono (fun ε small => by
      constructor <;> linarith [small.1, small.2])⟩)
  have increment := (right.sub left).norm
  simp only [Function.comp_apply, start, finish] at increment
  have scaled := ((source.const_add M.toReal).mul ((target.sub source).mul_const ‖h‖))
  simp only [add_zero, sub_zero, one_mul] at scaled
  have bound : ‖f (x + h) - f x‖ ≤ M.toReal * ‖h‖ := by
    apply le_of_tendsto_of_tendsto increment scaled
    filter_upwards [near] with ε small
    by_contra! failure
    obtain ⟨t, member, w, converges, members, fails⟩ :=
      formula_10_49_prime (K := K) (f := f) (x := x) (h := h) (C := M.toReal) (ε := ε)
        (by linarith [small.2] : ε ≤ 1 - ε) failure
    have subset : Icc ε (1 - ε) ⊆ Ioo (0 : ℝ) 1 :=
      fun _ inRange => ⟨small.1.trans_le inRange.1, inRange.2.trans_lt (by linarith [small.1])⟩
    have approaching := (continuousSegmentPoint (K := K) (x := x) (h := h)).continuousAt.tendsto.comp
      converges
    obtain ⟨n, estimate⟩ := (approaching.eventually (withinSegmentBound expansion (subset member)
      (le_iSup₂_of_le t (subset member) le_rfl) infinite small.1)).exists
    exact (fails n).not_ge (estimate ⟨w n, Ioo_subset_Icc_self (subset (members n)), rfl⟩)
  have estimate := ENNReal.ofReal_le_ofReal bound
  rwa [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal infinite] at estimate

abbrev FiniteIncrementOnRestrictedMapping := @p092_l38

-- PDF 92:43–44. Subtract A(th) along the segment as in the corollary.
-- The remainder estimate is unchanged on all admissible increments.
theorem p092_l43 (A : continuousLinearSubspace K X Y) (L : ℝ → continuousLinearSubspace K X Y)
    (continuous : ContinuousOn f (segmentDomain K x h)) (expansion : segmentExpansion x h f L) :
    ENNReal.ofReal ‖f (x + h) - f x - A.val h‖ ≤
      (⨆ t ∈ Ioo (0 : ℝ) 1, linearTransformationNorm (L t - A).val) * ENNReal.ofReal ‖h‖ := by
  let g := fun y => f y - A.val (y - x)
  have continuousA : Continuous A.val := A.property
  have continuousG : ContinuousOn g (segmentDomain K x h) :=
    continuous.sub (continuousA.comp (continuous_id.sub continuous_const)).continuousOn
  have restricted : segmentExpansion x h g (fun t => L t - A) := by
    intro t member
    obtain ⟨α, equation, remainder⟩ := expansion t member
    refine ⟨α, ?_, remainder⟩
    intro k belongs
    let y := segmentPoint K x h t
    change f (y + k) - A.val (y + k - x) - (f y - A.val (y - x)) =
      ((L t).val k - A.val k) + α k
    rw [sub_sub_sub_comm, ← map_sub, sub_sub_sub_cancel_right, add_sub_cancel_left,
      equation k belongs, add_sub_right_comm]
  have estimate := p092_l38 (fun t => L t - A) continuousG restricted
  simpa only [g, add_sub_cancel_left, sub_self, map_zero, sub_zero, sub_right_comm] using estimate

abbrev RestrictedLinearRemainderBound := @p092_l43

end
end Zorich.MathematicalAnalysis2.Chapter10
