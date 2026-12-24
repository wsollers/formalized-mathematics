import Zorich.MathematicalAnalysis2.Chapter10.NormedTransformationSpaces

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Filter Topology

variable {K : Type*} [RCLike K] {n : ℕ} {X : Fin n → Type*} {Y : Type*}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace K (X i)]
  [NormedAddCommGroup Y] [NormedSpace K Y]
  (sequence : ℕ → p074_l22 K X Y)

private def transformationCauchy : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
    continuousTransformationNorm (sequence i - sequence j) < ε

-- PDF 75:32–41. For each fixed tuple the norm of the difference
-- is bounded by the transformation norm times a fixed number.
private theorem evaluationCauchy (cauchy : transformationCauchy sequence) (x : ∀ i, X i) :
    CauchySeq (fun i => (sequence i).val x) := by
  let P := ∏ k, ‖x k‖
  have nonnegative : 0 ≤ P := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have positive : 0 < P + 1 := add_pos_of_nonneg_of_pos nonnegative one_pos
  apply Metric.cauchySeq_iff.mpr
  intro ε pos
  obtain ⟨N, small⟩ := cauchy _ (div_pos pos positive)
  refine ⟨N, fun i hi j hj => ?_⟩
  rw [dist_eq_norm]
  have estimate := formula_10_27 _ (continuousNormFinite (sequence i - sequence j)) x
  refine estimate.trans_lt ?_
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    ENNReal.toReal_nonneg).trans_lt ((lt_div_iff₀ positive).mp (small i hi j hj))

-- PDF 75:42–49. Pass both linearity laws to the limit with every other slot fixed.
private theorem pointwiseLimitMultilinear {A : (∀ i, X i) → Y}
    (converges : ∀ x, Tendsto (fun i => (sequence i).val x) atTop (𝓝 (A x))) :
    definition_10_2_2 K A := by
  intro x j
  constructor
  · intro u v
    apply tendsto_nhds_unique_of_eventuallyEq (converges _)
      ((converges (Function.update x j u)).add (converges (Function.update x j v)))
    exact Eventually.of_forall fun i => (sequence i).val.map_update_add x j u v
  intro c u
  apply tendsto_nhds_unique_of_eventuallyEq (converges _)
    (tendsto_const_nhds.smul (converges (Function.update x j u)))
  exact Eventually.of_forall fun i => (sequence i).val.map_update_smul x j c u

-- PDF 75:50–57. Fix j in the Cauchy tail and let i tend to infinity.
-- The same index N works simultaneously for all input tuples.
private theorem limitDifferenceBound (cauchy : transformationCauchy sequence)
    (A : multilinearTransformations K X Y)
    (converges : ∀ x, Tendsto (fun i => (sequence i).val x) atTop (𝓝 (A x)))
    {ε : ℝ} (pos : 0 < ε) :
    ∃ N, ∀ j ≥ N, formula_10_29 (A - (sequence j).val) ε := by
  obtain ⟨N, small⟩ := cauchy ε pos
  refine ⟨N, fun j hj x => ?_⟩
  change ‖A x - (sequence j).val x‖ ≤ _
  apply le_of_tendsto ((converges x).sub
    (tendsto_const_nhds (x := (sequence j).val x))).norm
  filter_upwards [eventually_ge_atTop N] with i hi
  have estimate := formula_10_27 _ (continuousNormFinite (sequence i - sequence j)) x
  exact estimate.trans (mul_le_mul_of_nonneg_right (small i hi j hj).le
    (Finset.prod_nonneg fun _ _ => norm_nonneg _))

-- PDF 76:3–7. The sum of one continuous map and its bounded
-- difference from the limit supplies a bound on the limit itself.
private theorem limitIsContinuous (A : multilinearTransformations K X Y) {j : ℕ} {ε : ℝ}
    (bound : formula_10_29 (A - (sequence j).val) ε) : Continuous A := by
  apply ((proposition_10_2_1 A).out 1 2).mp
  refine ⟨continuousTransformationNorm (sequence j) + ε, ?_⟩
  intro x
  rw [add_mul]
  calc
    ‖A x‖ = ‖(sequence j).val x + (A - (sequence j).val) x‖ := by
      change ‖A x‖ = ‖(sequence j).val x + (A x - (sequence j).val x)‖
      rw [add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add
      (formula_10_27 _ (continuousNormFinite (sequence j)) x) (bound x))

-- Use the metric induced by Proposition 2, with no completeness
-- hypothesis on any input space.
abbrev transformationNormedGroup (K : Type*) [RCLike K] (X : Fin n → Type*) (Y : Type*)
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace K (X i)]
    [NormedAddCommGroup Y] [NormedSpace K Y] : NormedAddCommGroup (p074_l22 K X Y) :=
  letI : Norm (p074_l22 K X Y) := ⟨continuousTransformationNorm⟩
  NormedAddCommGroup.ofCore (p075_l03 K X Y)

-- Proposition 3. The printed one-variable argument works in all
-- arities with the product of the input norms in place of ‖x‖.
theorem proposition_10_2_3 [CompleteSpace Y] :
    letI := transformationNormedGroup K X Y
    CompleteSpace (p074_l22 K X Y) := by
  letI := transformationNormedGroup K X Y
  apply Metric.complete_of_cauchySeq_tendsto
  intro sequence isCauchy
  have cauchy : transformationCauchy sequence := by
    intro ε pos
    obtain ⟨N, small⟩ := Metric.cauchySeq_iff.mp isCauchy ε pos
    refine ⟨N, fun i hi j hj => ?_⟩
    have close := small i hi j hj
    rw [dist_eq_norm] at close
    exact close
  choose f converges using fun x =>
    cauchySeq_tendsto_of_complete (evaluationCauchy sequence cauchy x)
  let A := (pointwiseLimitMultilinear sequence (A := f) converges).toMultilinearMap
  have difference {ε : ℝ} (pos : 0 < ε) := limitDifferenceBound sequence cauchy A converges pos
  obtain ⟨N, bound⟩ := difference one_pos
  let limit : p074_l22 K X Y := ⟨A, limitIsContinuous sequence A (bound N le_rfl)⟩
  refine ⟨limit, Metric.tendsto_atTop.mpr ?_⟩
  intro ε pos
  obtain ⟨M, small⟩ := difference (half_pos pos)
  refine ⟨M, fun j hj => ?_⟩
  rw [dist_comm, dist_eq_norm]
  exact (ENNReal.toReal_le_of_le_ofReal (half_pos pos).le
    (transformationNorm_le_of_bound _ (small j hj))).trans_lt (half_lt_self pos)

abbrev CompleteSpaceOfContinuousTransformations := @proposition_10_2_3

end
end Zorich.MathematicalAnalysis2.Chapter10
