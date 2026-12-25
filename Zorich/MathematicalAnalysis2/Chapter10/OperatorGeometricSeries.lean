import Zorich.MathematicalAnalysis2.Chapter10.InversePerturbationBound
import Zorich.MathematicalAnalysis2.Chapter10.CompleteTransformationSpace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Ring

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

variable {K : Type*} [RCLike K] {X : Type*} [NormedAddCommGroup X] [NormedSpace K X]

-- Proposition 3 of §10.2 for one input, in the notation of Example 6.
-- Passing to a one-tuple preserves distances by the norm identification.
theorem completeOperatorSpace (K : Type*) [RCLike K] (X : Type*)
    [NormedAddCommGroup X] [NormedSpace K X] [CompleteSpace X] :
    CompleteSpace (X →L[K] X) := by
  let package : (X →L[K] X) ≃ continuousLinearSubspace K X X :=
    { toFun := textbookOperator
      invFun := fun A => ⟨A.val, A.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  letI := transformationNormedGroup K (fun _ : Fin 1 => X) X
  let oneInput : (X →L[K] X) ≃ᵢ p074_l22 K (fun _ : Fin 1 => X) X :=
    { toEquiv := package.trans (asOneInputTransformation K X X).toEquiv
      isometry_toFun := Isometry.of_dist_eq fun A B => by
        rw [dist_eq_norm, dist_eq_norm]
        exact textbookOperatorNorm (A - B) }
  exact oneInput.completeSpace_iff.mpr proposition_10_2_3

-- PDF 84:27–34. Repeated composition gives the same majorant in every
-- degree, including degree zero on the zero-dimensional space.
theorem operatorPowerBound (Δ : X →L[K] X) {q : ℝ} (bound : ‖Δ‖ ≤ q) (n : ℕ) :
    ‖Δ ^ n‖ ≤ q ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ n inductionBound =>
    rw [pow_succ, pow_succ]
    exact (compositionNormBound (Δ ^ n) Δ).trans
      (mul_le_mul inductionBound bound (norm_nonneg _) (pow_nonneg ((norm_nonneg Δ).trans bound) n))

-- PDF 84:21–47. Compare the norms with the scalar geometric series.
-- Absolute convergence permits multiplication on either side and
-- cancellation of the common tail, leaving only the identity.
theorem formula_10_35 [CompleteSpace X] (Δ : X →L[K] X) {q : ℝ}
    (bound : ‖Δ‖ ≤ q) (small : q < 1) :
    Summable (fun n : ℕ => ‖Δ ^ n‖) ∧ 1 - Δ ∈ invertibleOperators K X X ∧
      operatorInverse (1 - Δ) = ∑' n : ℕ, Δ ^ n := by
  letI := completeOperatorSpace K X
  have geometric := summable_geometric_of_lt_one ((norm_nonneg Δ).trans bound) small
  have absolute : Summable (fun n : ℕ => ‖Δ ^ n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (operatorPowerBound Δ bound) geometric
  have converges : Summable (fun n : ℕ => Δ ^ n) := absolute.of_norm
  let S := ∑' n : ℕ, Δ ^ n
  have cancel : S - (∑' n : ℕ, Δ ^ (n + 1)) = 1 := by
    rw [sub_eq_iff_eq_add]
    simpa only [pow_zero] using converges.tsum_eq_zero_add
  have leftProduct : S * (1 - Δ) = 1 := by
    rw [mul_sub, mul_one]
    unfold S
    rw [← converges.tsum_mul_right]
    simpa only [pow_succ] using cancel
  have rightProduct : (1 - Δ) * S = 1 := by
    rw [sub_mul, one_mul]
    unfold S
    rw [← converges.tsum_mul_left]
    simpa only [pow_succ'] using cancel
  have left : Function.LeftInverse S (1 - Δ : X →L[K] X) := fun x =>
    congrArg (fun T : X →L[K] X => T x) leftProduct
  have right : Function.RightInverse S (1 - Δ : X →L[K] X) := fun x =>
    congrArg (fun T : X →L[K] X => T x) rightProduct
  exact ⟨absolute, ⟨S, left, right⟩, operatorInverse_eq left right⟩

abbrev InverseByOperatorGeometricSeries := @formula_10_35

end
end Zorich.MathematicalAnalysis2.Chapter10
