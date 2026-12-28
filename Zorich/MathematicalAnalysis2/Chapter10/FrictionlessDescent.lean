import Zorich.MathematicalAnalysis2.Chapter10.FixedEndpointVariations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set MeasureTheory

-- PDF 109:26–40. The vertical coordinate x increases downwards.
-- The graph model restricts the search to paths y = f(x) from
-- the origin to the point (x₁,y₁), with both coordinates positive.
def descentGraphs {x₁ : ℝ} (down : 0 < x₁) (y₁ : ℝ) : Set (differentiableCurves 0 x₁) :=
  {f | 0 < y₁ ∧ f ∈ fixedEndpointCurves down.le 0 y₁}

-- PDF 109:41–44. In time coordinates, the total acceleration
-- consists of gravity (g,0) and the reaction per unit mass
-- (n₁,n₂). For a frictionless constraint the latter is normal
-- to the velocity. No acceleration at the endpoints is required.
structure FrictionlessMotion (g T : ℝ) (x y vx vy : ℝ → ℝ) : Prop where
  depthContinuous : ContinuousOn x (Icc 0 T)
  horizontalContinuous : ContinuousOn y (Icc 0 T)
  verticalSpeedContinuous : ContinuousOn vx (Icc 0 T)
  horizontalSpeedContinuous : ContinuousOn vy (Icc 0 T)
  velocity : ∀ t ∈ Ioo 0 T, HasDerivAt x (vx t) t ∧ HasDerivAt y (vy t) t
  forces : ∀ t ∈ Ioo 0 T, ∃ n₁ n₂ : ℝ, HasDerivAt vx (g + n₁) t ∧
    HasDerivAt vy n₂ t ∧ n₁ * vx t + n₂ * vy t = 0

variable {g T : ℝ} {x y vx vy : ℝ → ℝ}

-- Supplied derivation. Differentiate the squared speed minus 2gx.
-- Gravity cancels the potential term and the normal force
-- contributes zero power, so the energy is constant.
theorem FrictionlessMotion.energy (motion : FrictionlessMotion g T x y vx vy)
    {t : ℝ} (inside : t ∈ Icc 0 T) :
    vx t ^ 2 + vy t ^ 2 - 2 * g * x t = vx 0 ^ 2 + vy 0 ^ 2 - 2 * g * x 0 := by
  let E := fun s => vx s ^ 2 + vy s ^ 2 - 2 * g * x s
  have continuous : ContinuousOn E (Icc 0 T) :=
    ((motion.verticalSpeedContinuous.pow 2).add (motion.horizontalSpeedContinuous.pow 2)).sub
      (continuousOn_const.mul motion.depthContinuous)
  have power (s : ℝ) (member : s ∈ Ioo 0 t) : HasDerivAt E 0 s := by
    have interior : s ∈ Ioo 0 T := ⟨member.1, member.2.trans_le inside.2⟩
    obtain ⟨n₁, n₂, vertical, horizontal, normal⟩ := motion.forces s interior
    have depth := (motion.velocity s interior).1
    have derivative := ((vertical.fun_pow 2).add (horizontal.fun_pow 2)).sub
      (depth.const_mul (2 * g))
    norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at derivative
    have cancellation : 2 * vx s * (g + n₁) + 2 * vy s * n₂ - 2 * g * vx s = 0 := by
      linear_combination 2 * normal
    rw [cancellation] at derivative
    exact derivative
  have balance := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f' := fun _ => 0) inside.1 (continuous.mono (Icc_subset_Icc_right inside.2))
    power intervalIntegrable_const
  apply sub_eq_zero.mp
  exact balance.symm.trans (by simp)

-- The nonnegative square root gives the speed, independently of
-- the direction of the track. At release it gives zero as well.
theorem formula_10_83 (gravity : 0 < g) (motion : FrictionlessMotion g T x y vx vy)
    (origin : x 0 = 0) (verticalRest : vx 0 = 0) (horizontalRest : vy 0 = 0)
    {t : ℝ} (inside : t ∈ Icc 0 T) :
    0 ≤ x t ∧ Real.sqrt (vx t ^ 2 + vy t ^ 2) = Real.sqrt (2 * g * x t) := by
  have balance := motion.energy inside
  rw [origin, verticalRest, horizontalRest] at balance
  have speed : vx t ^ 2 + vy t ^ 2 = 2 * g * x t := by linarith
  refine ⟨?_, congrArg Real.sqrt speed⟩
  have nonnegative : 0 ≤ 2 * g * x t := speed ▸ add_nonneg (sq_nonneg _) (sq_nonneg _)
  exact nonneg_of_mul_nonneg_right nonnegative (by positivity)

abbrev SpeedOfDescentFromRest := @formula_10_83

end
end Zorich.MathematicalAnalysis2.Chapter10
