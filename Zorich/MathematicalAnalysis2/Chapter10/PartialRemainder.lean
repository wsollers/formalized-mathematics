import Zorich.MathematicalAnalysis2.Chapter10.SuccessiveIncrements

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Filter Topology Set
open scoped ENNReal

variable {K : Type*} [RCLike K] {m : ℕ} {X : Fin m → Type*} {Y : Type*}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace K (X i)]
  [NormedAddCommGroup Y] [NormedSpace K Y] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {U : Set (PiLp p X)} {f : PiLp p X → Y}
  {D : ∀ i, PiLp p X → continuousLinearSubspace K (X i) Y}

-- During step i only the ith variable changes, from aᵢ to aᵢ + hᵢ.
def coordinateStep (K : Type*) [RCLike K] [∀ i, NormedSpace K (X i)]
    (x h : PiLp p X) (i : Fin m) (t : ℝ) : PiLp p X :=
  let a := incrementStage x h (i.val + 1)
  coordinateSlice a i (segmentPoint K (a i) (h i) t)

-- Apply the corollary to the partial mapping on just this segment.
-- Only its own differential, at points of that segment, is required.
omit [Fact (1 ≤ p)] in
theorem stepRemainder (partials : hasPartialDerivativesOn U f D)
    (x h : PiLp p X) (i : Fin m)
    (contained : ∀ t ∈ Icc (0 : ℝ) 1, coordinateStep K x h i t ∈ U) :
    ENNReal.ofReal ‖f (incrementStage x h i.val) - f (incrementStage x h (i.val + 1)) -
        (D i x).val (h i)‖ ≤
      (⨆ t ∈ Ioo (0 : ℝ) 1,
        linearTransformationNorm (D i (coordinateStep K x h i t) - D i x).val) *
          ENNReal.ofReal ‖h i‖ := by
  let a := incrementStage x h (i.val + 1)
  let g := definition_10_3_3 f a i
  let S := segmentDomain K (a i) (h i)
  have subset : S ⊆ partialDomain U a i := by
    rintro _ ⟨t, member, rfl⟩
    exact contained t member
  have continuous : ContinuousOn g S := by
    intro u member
    obtain ⟨inside, expansion⟩ := partialAlongSlice partials a i u (subset member)
    exact (p079_l24 (K := K) (E := partialDomain U a i)
      (f := g) (x := u) ⟨inside, D i (coordinateSlice a i u), expansion⟩).continuousWithinAt
  have expansion : segmentExpansion (a i) (h i) g (fun t => D i (coordinateStep K x h i t)) := by
    intro t member
    obtain ⟨_, α, equation, small⟩ := partialAlongSlice partials a i
      (segmentPoint K (a i) (h i) t) (contained t (Ioo_subset_Icc_self member))
    refine ⟨α, fun k belongs => equation k (subset belongs), small.mono ?_⟩
    exact nhdsWithin_mono _ (fun _ admissible => ⟨admissible.1, subset admissible.2⟩)
  have estimate := p092_l43 (D i x) _ continuous expansion
  have first : g (a i) = f a := by rw [show g = definition_10_3_3 f a i from rfl,
    definition_10_3_3, coordinateSliceAtBase]
  have last : g (a i + h i) = f (incrementStage x h i.val) := by
    change f (a + PiLp.single p i (a i + h i - a i)) = _
    rw [add_sub_cancel_left, show a + PiLp.single p i (h i) = _ from nextStage x h i]
  rw [first, last] at estimate
  exact estimate

-- PDF 95:52–65. The triangle inequality sums the separate errors.
-- As in (10.57), the ith supremum is only over the ith segment.
theorem formula_10_57 (partials : hasPartialDerivativesOn U f D)
    (x h : PiLp p X)
    (contained : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, coordinateStep K x h i t ∈ U) :
    ENNReal.ofReal ‖f (x + h) - f x - (p095_l32 D x).val h‖ ≤
      ∑ i, (⨆ t ∈ Ioo (0 : ℝ) 1,
        linearTransformationNorm (D i (coordinateStep K x h i t) - D i x).val) *
          ENNReal.ofReal ‖h i‖ := by
  rw [p095_l38 f D x h]
  refine (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
  exact Finset.sum_le_sum fun i _ => stepRemainder partials x h i (contained i)

-- For each i the entire step lies near x when h is small. The base
-- approaches x and the distance from it is bounded by ‖hᵢ‖ ≤ ‖h‖.
theorem stepsNearPoint (x : PiLp p X) (i : Fin m) {V : Set (PiLp p X)} (near : V ∈ 𝓝 x) :
    ∀ᶠ h in 𝓝 (0 : PiLp p X), ∀ t ∈ Icc (0 : ℝ) 1, coordinateStep K x h i t ∈ V := by
  obtain ⟨r, positive, subset⟩ := Metric.mem_nhds_iff.mp near
  filter_upwards [(stageLimit x (i.val + 1)).eventually (Metric.ball_mem_nhds x (half_pos positive)),
    Metric.ball_mem_nhds (0 : PiLp p X) (half_pos positive)] with h close small
  intro t member
  let a := incrementStage x h (i.val + 1)
  have length : dist (coordinateStep K x h i t) a ≤ ‖h‖ := by
    calc
      _ = dist (coordinateSlice a i (segmentPoint K (a i) (h i) t)) (coordinateSlice a i (a i)) := by
        rw [coordinateSliceAtBase]
        rfl
      _ = t * ‖h i‖ := by
        rw [(coordinateSliceIsometry a i).dist_eq, dist_eq_norm, segmentPoint, add_sub_cancel_left,
          norm_smul, RCLike.norm_ofReal, abs_of_nonneg member.1]
      _ ≤ ‖h‖ := (mul_le_of_le_one_left (norm_nonneg _) member.2).trans (PiLp.norm_apply_le h i)
  apply subset
  rw [Metric.mem_ball, ← add_halves r]
  rw [Metric.mem_ball, dist_zero_right] at small
  exact (dist_triangle _ a _).trans_lt (add_lt_add (length.trans_lt small) close)

abbrev PartialDerivativeRemainderBound := @formula_10_57

end
end Zorich.MathematicalAnalysis2.Chapter10
