import Zorich.MathematicalAnalysis2.Chapter10.ExponentialExpansion
import Zorich.MathematicalAnalysis2.Chapter10.CommutingExponentialIncrement

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Asymptotics Filter Topology

variable {K : Type*} [RCLike K]
local notation "ScalarOp" => K →L[K] K

-- On the scalar field the value at 1 determines the whole operator.
private theorem multiplicationByValueAtOne (A : ScalarOp) : A = A 1 • (1 : ScalarOp) := by
  apply ContinuousLinearMap.ext
  intro x
  calc
    A x = A (x • (1 : K)) := by rw [smul_eq_mul, mul_one]
    _ = x • A 1 := A.map_smul x 1
    _ = (A 1 • (1 : ScalarOp)) x := mul_comm _ _

private theorem commuteOnScalarField (A h : ScalarOp) : Commute A h := by
  rw [multiplicationByValueAtOne A, multiplicationByValueAtOne h]
  show _ * _ = _ * _
  apply ContinuousLinearMap.ext
  intro x
  exact mul_left_comm (A 1) (h 1) x

-- PDF 86:9–12. On the real or complex line every increment commutes
-- with A. Apply the preceding remark to the linear term of (10.38).
theorem formula_10_39 (A : ScalarOp) :
    (fun h => formula_10_37 (A + h) - formula_10_37 A - formula_10_37 A * h)
      =o[𝓝 0] (fun h => h) := by
  simpa only [p086_l07 (commuteOnScalarField A _)] using formula_10_38_corrected A

-- The identification a ↦ aE also takes the scalar exponential series
-- to the operator series, term by term.
private theorem exponentialOnScalarMultiples (a : K) :
    formula_10_37 (a • (1 : ScalarOp)) = NormedSpace.exp a • (1 : ScalarOp) := by
  apply (example_10_3_7 _).2.unique
  convert (NormedSpace.expSeries_div_hasSum_exp a).smul_const (1 : ScalarOp) using 1
  funext n
  rw [exponentialTerm, smul_pow, one_pow, smul_smul, div_eq_inv_mul]

theorem scalarExponentialExpansion (a : K) :
    (fun h => NormedSpace.exp (a + h) - NormedSpace.exp a - NormedSpace.exp a * h)
      =o[𝓝 0] (fun h => h) := by
  have tends : Tendsto (fun h : K => h • (1 : ScalarOp)) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul K (1 : ScalarOp)] using (show Continuous (fun h : K => h • (1 : ScalarOp)) from
      continuous_id.smul continuous_const).tendsto 0
  have small := (formula_10_39 (a • (1 : ScalarOp))).comp_tendsto tends
  apply IsLittleO.of_bound
  intro ε positive
  filter_upwards [small.bound positive] with h bound
  have sum : a • (1 : ScalarOp) + h • (1 : ScalarOp) = (a + h) • (1 : ScalarOp) :=
    (add_smul a h (1 : ScalarOp)).symm
  have difference (x y : K) : x • (1 : ScalarOp) - y • (1 : ScalarOp) =
      (x - y) • (1 : ScalarOp) := (sub_smul x y (1 : ScalarOp)).symm
  simpa only [Function.comp_apply, sum, exponentialOnScalarMultiples,
    smul_mul_assoc, one_mul, smul_smul, difference, norm_smul, norm_one, mul_one] using bound

abbrev ExpansionOnScalarField := @formula_10_39

end
end Zorich.MathematicalAnalysis2.Chapter10
