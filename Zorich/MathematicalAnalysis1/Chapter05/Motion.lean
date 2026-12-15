import Zorich.MathematicalAnalysis1.Chapter03.FunctionLimits
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Filter Topology Set Asymptotics

-- 192:5-193:12 definition CentralForce | (5.1–2) Use displacement toward the attracting body, away from collision, in an inertial frame.
def p192_l05 (m M G x y : ℝ) (a : ℝ × ℝ) : Prop :=
  0 < m ∧ 0 < M ∧ 0 < G ∧ 0 < x^2+y^2 ∧
    m • a = (G*m*M / Real.sqrt (x^2+y^2)^3) • (-x,-y)

-- 193:4-10 figure InwardDisplacement | Fig. 5.1: the star is the coordinate origin, so the attraction vector reverses the radius.
theorem figure_5_1 (x y : ℝ) : (0 : ℝ × ℝ) - (x,y) = (-x,-y) := by simp

-- 193:13-20 definition InstantaneousAcceleration | Differentiate velocity, itself the derivative of the position vector.
theorem p193_l13 (r v : ℝ → ℝ × ℝ) (t : ℝ) (a : ℝ × ℝ)
    (h : ∀ s, HasDerivAt r (v s) s) (k : HasDerivAt v a t) :
    HasDerivAt (deriv r) a t := by
  rw [show deriv r = v from funext fun s => (h s).deriv]
  exact k

-- 193:21-40 claim UniformTrajectory | (5.3) Unit displacement gives the velocity; all equal time steps give equal displacements.
theorem p193_l21 (p v : ℝ × ℝ) (t h : ℝ) :
    let r := fun s : ℝ => p + s • v
    r 1 - r 0 = v ∧ r (t+h) - r t = h • v ∧ HasDerivAt r v t := by
  dsimp
  exact ⟨by simp, by rw [add_smul]; abel,
    by simpa using ((hasDerivAt_id' t).smul_const v).const_add p⟩

-- 194:12-23 claim BoundedRate | A derivative bound on the time segment bounds total change and gives relative continuity.
theorem p194_l12 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P v : ℝ → V} {c t : ℝ} (ht : 0 ≤ t)
    (h : ∀ s ∈ Icc 0 t, HasDerivWithinAt P (v s) (Icc 0 t) s)
    (b : ∀ s ∈ Ico 0 t, ‖v s‖ ≤ c) :
    ContinuousOn P (Icc 0 t) ∧ ‖P t - P 0‖ ≤ c*t :=
  ⟨fun s hs => (h s hs).continuousWithinAt, by
    simpa using norm_image_sub_le_of_norm_deriv_le_segment' h b t (right_mem_Icc.mpr ht)⟩

-- 194:8-16 claim Inertia | In the absence of force positive mass implies constant velocity.
theorem p194_l08 {v a : ℝ → ℝ × ℝ} {m t : ℝ} (hm : 0 < m) (ht : 0 ≤ t)
    (h : ∀ s ∈ Icc 0 t, HasDerivWithinAt v (a s) (Icc 0 t) s)
    (force : ∀ s ∈ Ico 0 t, m • a s = 0) : v t = v 0 := by
  have b := (p194_l12 (c := 0) ht h fun s hs => by
    simp [(smul_eq_zero.mp (force s hs)).resolve_left hm.ne']).2
  apply sub_eq_zero.mp
  simpa using b

variable {r : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ}

-- 194:4-195:24 figure MagnifiedTrajectory | Fig. 5.2a–c and (5.5): relative error measured against time vanishes even at rest.
theorem figure_5_2 : HasDerivAt r v t ↔
    (fun s => r s - r t - (s-t) • v) =o[𝓝 t] (fun s => s-t) :=
  hasDerivAt_iff_isLittleO

-- 195:12-19 claim MovingScale | (5.4) and note 4: nonzero velocity makes length of the linear term comparable with elapsed time.
theorem p195_l12 (hv : v ≠ 0) (s : ℝ) :
    ‖(s-t) • v‖ = |s-t| * ‖v‖ ∧ |s-t| = ‖(s-t) • v‖ / ‖v‖ := by
  simp [norm_smul, Real.norm_eq_abs, hv]

-- 195:25-70 claim VelocityLimit | (5.6) The vector slope has a unique limit, equivalently its two coordinates have the indicated limits.
theorem p195_l25 : HasDerivAt r v t ↔
    Tendsto (fun s => ((r s).1 - (r t).1)/(s-t)) (𝓝[≠] t) (𝓝 v.1) ∧
    Tendsto (fun s => ((r s).2 - (r t).2)/(s-t)) (𝓝[≠] t) (𝓝 v.2) := by
  rw [hasDerivAt_iff_tendsto_slope, nhds_prod_eq, tendsto_prod_iff']
  simp [slope_def_field, slope_def_module, div_eq_inv_mul]

-- 196:4-15 claim TrajectoryTangent | (5.7) A nonstationary tangent parametrizes a genuine line with the same velocity.
theorem p196_l04 (hv : v ≠ 0) :
    let L := fun s : ℝ => r t + (s-t) • v
    Function.Injective L ∧ L t = r t ∧ HasDerivAt L v t := by
  dsimp
  refine ⟨fun x y h => ?_,by simp,by
    simpa using (((hasDerivAt_id' t).sub_const t).smul_const v).const_add (r t)⟩
  have e : ((x-t)-(y-t)) • v = 0 := by rw [sub_smul,add_left_cancel h,sub_self]
  linarith [(smul_eq_zero.mp e).resolve_right hv]

-- 196:16-46 claim KeplerEquations | (5.8) Equivalence to the two scalar equations for the acceleration components.
theorem p196_l16 {m M G x y u w : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hg : 0 < G) (hr : 0 < x^2+y^2) :
    p192_l05 m M G x y (u,w) ↔
      u = -G*M*x / Real.sqrt (x^2+y^2)^3 ∧
      w = -G*M*y / Real.sqrt (x^2+y^2)^3 := by
  have h := Real.sqrt_pos.2 hr
  simp only [p192_l05,hm,hM,hg,hr,true_and,Prod.smul_mk,smul_eq_mul,Prod.mk.injEq]
  constructor
  · rintro ⟨a,b⟩
    constructor <;> apply mul_left_cancel₀ hm.ne'
    · rw [a]; ring
    · rw [b]; ring
  rintro ⟨rfl,rfl⟩
  constructor <;> ring

abbrev CentralForce := @p192_l05
abbrev InwardDisplacement := @figure_5_1
abbrev InstantaneousAcceleration := @p193_l13
abbrev UniformTrajectory := @p193_l21
abbrev BoundedRate := @p194_l12
abbrev Inertia := @p194_l08
abbrev MagnifiedTrajectory := @figure_5_2
abbrev MovingScale := @p195_l12
abbrev VelocityLimit := @p195_l25
abbrev TrajectoryTangent := @p196_l04
abbrev KeplerEquations := @p196_l16

end
end Zorich.MathematicalAnalysis1.Chapter05
