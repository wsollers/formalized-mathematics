import Tao.Analysis2.Chapter03.ShrinkingPulse
import Tao.Analysis2.Chapter03.TranslatingPulse
import Tao.Analysis2.Chapter03.StepAntiderivative
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Normed

/-! Example 3.2.6. The continuous variant (PDF 57).
The integral uses upper and lower step approximations. -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Filter Set Topology

def smoothPulse (n : ℕ) (x : ℝ) := 2 * (((n : ℝ) + 1) * x^n) * (1 - x^(n+1))

theorem smoothPulseContinuous (n : ℕ) : Continuous (smoothPulse n) :=
  (continuous_const.mul (continuous_const.mul (continuous_id.pow n))).mul
    (continuous_const.sub (continuous_id.pow (n+1)))

theorem smoothPulseIntegral (n : ℕ) : RiemannArea (smoothPulse n) 0 1 1 := by
  let F (x : ℝ) := x^(n+1) * (2 - x^(n+1))
  have derivative (x : ℝ) : HasDerivAt F (smoothPulse n x) x := by
    have power := hasDerivAt_pow (n+1) x
    apply (power.mul (power.const_sub 2)).congr_deriv
    simp [smoothPulse]
    ring
  have area := RiemannArea.ofDerivative (smoothPulseContinuous n) derivative
  norm_num [F] at area
  exact area

theorem p057_l60 :
    (∀ n, Continuous (smoothPulse n) ∧ RiemannArea (smoothPulse n) 0 1 1) ∧
    PointwiseIn RealDistance (fun n (x : UnitSegment) => smoothPulse n x) (fun _ => 0) ∧
    RiemannArea (fun _ => 0) 0 1 0 := by
  refine ⟨fun n => ⟨smoothPulseContinuous n, smoothPulseIntegral n⟩,
    fun x => convergenceBridge.mpr ?_, RiemannArea.zero zero_le_one⟩
  rcases x.property.2.eq_or_lt with atOne | belowOne
  · simp [smoothPulse, atOne]
  have powers := tendsto_pow_atTop_nhds_zero_of_lt_one x.property.1 belowOne
  have weighted := tendsto_self_mul_const_pow_of_lt_one x.property.1 belowOne
  have product := ((weighted.add powers).const_mul 2).mul ((powers.mul_const (x : ℝ)).const_sub 1)
  rw [zero_add, mul_zero, zero_mul] at product
  exact product.congr fun n => by simp only [smoothPulse, pow_succ, add_mul, one_mul]

abbrev ContinuousPulseLosesArea := p057_l60

end

end Tao.Analysis2.Chapter03
