import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.Operators
import Mathlib.Analysis.Normed.Operator.NNNorm

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

open Module Metric
local notation "E" n:max => EuclideanSpace ℝ (Fin n)
variable {n m k : ℕ}

theorem definition_9_6_noncommuting :
    ∃ A B : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ), B.comp A ≠ A.comp B := by
  let A := (LinearMap.fst ℝ ℝ ℝ).prod (0 : (ℝ × ℝ) →ₗ[ℝ] ℝ)
  let B := (LinearMap.snd ℝ ℝ ℝ).prod (LinearMap.fst ℝ ℝ ℝ)
  refine ⟨A, B, fun e => ?_⟩
  have q : (1:ℝ) = 0 := congrArg (fun f : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) => (f (1,0)).2) e
  exact one_ne_zero q
noncomputable abbrev NoncommutingOperators := @definition_9_6_noncommuting

theorem definition_9_6_norm (A : E n →ₗ[ℝ] E m) :
    sSup ((fun x => ‖A x‖) '' closedBall 0 1) = ‖A.toContinuousLinearMap‖ :=
  A.toContinuousLinearMap.sSup_unitClosedBall_eq_norm
noncomputable abbrev ClosedBallOperatorNorm := @definition_9_6_norm

theorem definition_9_6_bound [NeZero n] (A : E n →L[ℝ] E m) (c : ℝ) :
    (∀ x, ‖A x‖ ≤ ‖A‖ * ‖x‖) ∧ ((∀ x, ‖A x‖ ≤ c * ‖x‖) → ‖A‖ ≤ c) := by
  refine ⟨A.le_opNorm, fun h => A.opNorm_le_bound ?_ h⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : E n)
  exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h x)) (norm_pos_iff.mpr hx)
noncomputable abbrev LeastOperatorBound := @definition_9_6_bound

theorem theorem_9_7 (A : E n →ₗ[ℝ] E m) :
    ‖A.toContinuousLinearMap‖ ≤ ∑ i : Fin n, ‖A (EuclideanSpace.single i 1)‖ ∧
    UniformContinuous A := by
  let B := A.toContinuousLinearMap
  refine ⟨B.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) (fun x => ?_), B.uniformContinuous⟩
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have q := congrArg B (e.sum_repr x)
  rw [map_sum] at q
  rw [← q, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul, norm_smul, mul_comm]
  simpa [e, B, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
    mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x i) (norm_nonneg (B (e i)))
noncomputable abbrev FiniteUniformOperator := @theorem_9_7

theorem theorem_9_7_metric (A B : E n →L[ℝ] E m) (c : ℝ) :
    ‖A + B‖ ≤ ‖A‖ + ‖B‖ ∧ ‖c • A‖ = |c| * ‖A‖ ∧ dist A B = ‖A - B‖ :=
  ⟨norm_add_le _ _, norm_smul _ _, dist_eq_norm _ _⟩
noncomputable abbrev OperatorMetric := @theorem_9_7_metric

theorem theorem_9_7_product (A : E n →L[ℝ] E m) (B : E m →L[ℝ] E k) :
    ‖B.comp A‖ ≤ ‖B‖ * ‖A‖ := B.opNorm_comp_le A
noncomputable abbrev ProductNormBound := @theorem_9_7_product

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
