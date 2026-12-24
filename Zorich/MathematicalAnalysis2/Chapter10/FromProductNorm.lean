import Zorich.MathematicalAnalysis2.Chapter10.MapsFromProducts
import Zorich.MathematicalAnalysis2.Chapter10.LinearTransformationNorm
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Data.ENNReal.BigOperators

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open scoped ENNReal

variable {K : Type*} [RCLike K] {Y : Type*} [NormedAddCommGroup Y] [NormedSpace K Y]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]

-- Use (10.26) to write the estimate (10.28) also for an infinite
-- transformation norm. At the zero vector both sides vanish.
theorem linearImageEstimate (A : E →ₗ[K] Y) (x : E) :
    ENNReal.ofReal ‖A x‖ ≤ linearTransformationNorm A * ENNReal.ofReal ‖x‖ := by
  by_cases zero : x = 0
  · simp [zero]
  have ratio : ENNReal.ofReal (‖A x‖ / ‖x‖) ≤ linearTransformationNorm A := by
    rw [(formula_10_26 A).1]
    exact le_iSup₂_of_le x zero le_rfl
  have estimate := mul_le_mul_of_nonneg_right ratio (bot_le : 0 ≤ ENNReal.ofReal ‖x‖)
  rw [← ENNReal.ofReal_mul (div_nonneg (norm_nonneg _) (norm_nonneg _)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr zero)] at estimate
  exact estimate

theorem linearNormFromEstimate (A : E →ₗ[K] Y) (M : ℝ≥0∞)
    (bound : ∀ x, ENNReal.ofReal ‖A x‖ ≤ M * ENNReal.ofReal ‖x‖) :
    linearTransformationNorm A ≤ M := by
  rw [(formula_10_26 A).1.trans (formula_10_26 A).2]
  apply iSup₂_le
  intro x unit
  simpa only [unit, ENNReal.ofReal_one, mul_one] using bound x

variable {m : ℕ} {X : Fin m → Type*}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace K (X i)]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (A : PiLp p X →ₗ[K] Y)

-- Use exactly the axis restrictions of (10.21). Only the norm on
-- the direct product changes when the exponent changes.
def axisRestriction (i : Fin m) : X i →ₗ[K] Y :=
  formula_10_21 (A.comp (WithLp.linearEquiv p K (∀ i, X i)).symm.toLinearMap) i

-- PDF 72:9–30. The sum of the norms bounds the norm of the map,
-- which in turn bounds the norm of each restriction.
theorem example_10_2_9_prime :
    linearTransformationNorm A ≤ ∑ i, linearTransformationNorm (axisRestriction A i) ∧
    ∀ i, linearTransformationNorm (axisRestriction A i) ≤ linearTransformationNorm A := by
  constructor
  · apply linearNormFromEstimate
    intro x
    -- Expand by (10.22) and successively bound every coordinate.
    have expansion : A x = ∑ i, axisRestriction A i (x i) :=
      formula_10_22 (A.comp (WithLp.linearEquiv p K (∀ i, X i)).symm.toLinearMap) x.ofLp
    rw [expansion, Finset.sum_mul]
    refine (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
    apply Finset.sum_le_sum
    intro i _
    exact (linearImageEstimate (axisRestriction A i) (x i)).trans
      (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le x i)) bot_le)
  -- On the i-th axis the product norm is the original norm of Xᵢ.
  intro i
  apply linearNormFromEstimate
  intro u
  have estimate := linearImageEstimate A (PiLp.single p i u)
  rw [PiLp.norm_single] at estimate
  exact estimate

abbrev NormOfMapFromProduct := @example_10_2_9_prime

end
end Zorich.MathematicalAnalysis2.Chapter10
