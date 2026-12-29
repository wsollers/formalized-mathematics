import Zorich.MathematicalAnalysis2.Chapter10.PolynomialMultiplication
import Zorich.MathematicalAnalysis2.Chapter10.OperatorInverseDifferential

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Polynomial Filter Topology
open scoped ENNReal

attribute [local instance] polynomialNormedGroup polynomialNormedSpace

-- Use the polynomial space of §10.2 Problem 5 with its integral norm.
-- The multiplication operator M is bounded, but (I − tM)P = 1
-- fails for t ≠ 0, as can be seen by evaluating at 1/t.
theorem polynomialIdentityNotInterior :
    let I : ℝ[X] →L[ℝ] ℝ[X] := 1
    let U := invertibleOperators ℝ ℝ[X] ℝ[X]
    I ∈ U ∧ I ∉ interior U := by
  let I : ℝ[X] →L[ℝ] ℝ[X] := 1
  let U := invertibleOperators ℝ ℝ[X] ℝ[X]
  refine ⟨⟨I, fun _ => rfl, fun _ => rfl⟩, ?_⟩
  intro interiorPoint
  have finite : linearTransformationNorm multiplyByX < ∞ := by
    rw [exercise_10_2_5_b]
    exact ENNReal.one_lt_top
  let M : ℝ[X] →L[ℝ] ℝ[X] :=
    ⟨multiplyByX, (finiteLinearNorm_iff_continuous multiplyByX).mp finite⟩
  have approach : Tendsto (fun t : ℝ => I - t • M) (𝓝[≠] 0) (𝓝 I) := by
    have near : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_smul, sub_zero] using
      (tendsto_const_nhds (x := I)).sub (near.smul (tendsto_const_nhds (x := M)))
  obtain ⟨t, invertible, nonzero⟩ :=
    ((approach.eventually (mem_interior_iff_mem_nhds.mp interiorPoint)).and
      self_mem_nhdsWithin).exists
  let P := operatorInverse (I - t • M) 1
  have equation : P - t • (X * P) = 1 := (operatorInverse_spec invertible).2 1
  have impossible := congrArg (eval t⁻¹) equation
  have ne : t ≠ 0 := nonzero
  rw [eval_sub, eval_smul, eval_mul, eval_X, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ne,
    one_mul, sub_self, eval_one] at impossible
  exact zero_ne_one impossible

end
end Zorich.MathematicalAnalysis2.Chapter10
