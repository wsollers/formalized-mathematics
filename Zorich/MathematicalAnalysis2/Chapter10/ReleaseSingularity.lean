import Zorich.MathematicalAnalysis2.Chapter10.DescentLagrangian

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set

-- PDF 112:43–44. On the depth axis √x L(x,0,0) = 1 for x > 0.
-- Continuity at the release point would force 0 = 1.
theorem descentLagrangianSingularity : ¬ Continuous descentLagrangian := by
  intro regular
  let axis : LagrangianPoint := WithLp.toLp 2 ![1, 0, 0]
  let product := fun x : ℝ => Real.sqrt x * descentLagrangian (x • axis)
  have continuous : Continuous product :=
    Real.continuous_sqrt.mul (regular.comp (continuous_id.smul continuous_const))
  have constant : EqOn product (fun _ => 1) (Ioi 0) := by
    intro x inside
    have positive : 0 < x := inside
    change Real.sqrt x * Real.sqrt ((1 + (x * 0) ^ 2) / (x * 1)) = 1
    rw [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero, mul_one, Real.sqrt_div zero_le_one,
      Real.sqrt_one, one_div, mul_inv_cancel₀ (Real.sqrt_pos.mpr positive).ne']
  have extendsToRelease := constant.closure continuous continuous_const
  rw [closure_Ioi] at extendsToRelease
  have atZero : product 0 = 1 := extendsToRelease (mem_Ici.mpr le_rfl)
  simp [product] at atZero

end
end Zorich.MathematicalAnalysis2.Chapter10
