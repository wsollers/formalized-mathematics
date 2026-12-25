import Zorich.MathematicalAnalysis2.Chapter10.MatrixNormEstimates
import Zorich.MathematicalAnalysis2.Chapter10.InnerProductNorm

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open scoped ENNReal InnerProductSpace

variable {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ (EuclideanCoordinates n))
  (A : Module.End ℝ (EuclideanCoordinates n))

-- The i-th row now consists of the coordinates of A* eᵢ.
private theorem rowSquareSum (i : Fin n) :
    (∑ j, (e.toBasis.repr (A (e.toBasis j)) i) ^ 2) = ‖LinearMap.adjoint A (e i)‖ ^ 2 := by
  rw [← e.repr.norm_map (LinearMap.adjoint A (e i)), EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_congr rfl
  intro j _
  rw [e.coe_toBasis_repr_apply, e.repr_apply_apply, e.repr_apply_apply,
    LinearMap.adjoint_inner_right, real_inner_comm (e i)]
  rfl

-- Evaluate the transformation on its own row vector. Its i-th
-- output coordinate equals the squared length of this row.
private theorem rowBound (i : Fin n) :
    ‖LinearMap.adjoint A (e i)‖ ≤ (linearTransformationNorm A).toReal := by
  let r := LinearMap.adjoint A (e i)
  have coordinate : e.repr (A r) i = ‖r‖ ^ 2 := by
    rw [e.repr_apply_apply, ← LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
  have estimate := formula_10_27 ((p066_l23 ℝ _ _).symm A)
    (finiteLinearTransformationNorm A) (fun _ => r)
  rw [Fin.prod_univ_one] at estimate
  by_cases zero : r = 0
  · change ‖r‖ ≤ _
    rw [zero, norm_zero]
    exact ENNReal.toReal_nonneg
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr zero)
  calc
    ‖r‖ * ‖r‖ = ‖e.repr (A r) i‖ := by
      rw [coordinate, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
    _ ≤ ‖e.repr (A r)‖ := PiLp.norm_apply_le _ _
    _ = ‖A r‖ := e.repr.norm_map _
    _ ≤ _ := estimate

-- Use (10.16) on each row and a unit input. Adding the inequalities
-- and taking the supremum on the sphere gives the middle estimate.
private theorem normBoundByMatrix :
    (linearTransformationNorm A).toReal ≤ Real.sqrt (matrixSquareSum e.toBasis A) := by
  apply ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _)
  rw [(formula_10_26 A).1.trans (formula_10_26 A).2]
  apply iSup₂_le
  intro x unit
  apply ENNReal.ofReal_le_ofReal
  apply Real.le_sqrt (norm_nonneg _) (by unfold matrixSquareSum; positivity) |>.mpr
  rw [← e.repr.norm_map (A x), EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  rw [e.repr_apply_apply, ← LinearMap.adjoint_inner_left, rowSquareSum]
  have bound := formula_10_16 (realInnerProductLaws (EuclideanCoordinates n))
    (LinearMap.adjoint A (e i)) x
  change ‖⟪LinearMap.adjoint A (e i), x⟫_ℝ‖ ^ 2 ≤
    ⟪LinearMap.adjoint A (e i), LinearMap.adjoint A (e i)⟫_ℝ * ⟪x, x⟫_ℝ at bound
  rwa [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, unit, one_pow, mul_one,
    Real.norm_eq_abs, sq_abs] at bound

-- PDF 77:28–37 with the extra orthonormality hypothesis explicit.
theorem exercise_10_2_4_d_corrected [NeZero n] : matrixNormEstimates e.toBasis A := by
  refine ⟨?_, normBoundByMatrix e A, ?_⟩
  · apply Finset.sup'_le
    intro i _
    rw [matrixRowLength, rowSquareSum, Real.sqrt_sq (norm_nonneg _)]
    exact rowBound e A i
  -- Sum the squared first estimate over all n rows.
  have bound : matrixSquareSum e.toBasis A ≤ (n : ℝ) * (linearTransformationNorm A).toReal ^ 2 := by
    calc
      _ ≤ ∑ _ : Fin n, (linearTransformationNorm A).toReal ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [rowSquareSum]
        exact pow_le_pow_left₀ (norm_nonneg _) (rowBound e A i) 2
      _ = _ := by simp
  apply (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact bound

abbrev MatrixNormEstimatesInOrthonormalBasis := @exercise_10_2_4_d_corrected

end
end Zorich.MathematicalAnalysis2.Chapter10
