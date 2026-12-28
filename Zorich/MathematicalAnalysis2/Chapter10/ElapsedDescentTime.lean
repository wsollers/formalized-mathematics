import Zorich.MathematicalAnalysis2.Chapter10.DescentTimeIntegral
import Zorich.MathematicalAnalysis2.Chapter10.FrictionlessDescent
import Mathlib.Analysis.Calculus.Deriv.Slope

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set MeasureTheory

variable {x₁ g T : ℝ} {x y vx vy : ℝ → ℝ} {f : differentiableCurves 0 x₁}

-- PDF 109:49–110:4. The time functional for every C¹ graph.
-- Divide the arc differential in (10.84) by √(2gx) and pull
-- the constant factor outside the integral. The value assigned
-- at depth zero plays no role in either integral.
theorem formula_10_85 (gravity : 0 < g) (down : 0 < x₁) (f : differentiableCurves 0 x₁) :
    let density := fun s => derivWithin (descentArc f) (Icc 0 x₁) s / Real.sqrt (2 * g * s)
    IntervalIntegrable density volume 0 x₁ ∧
    (∫ s in (0 : ℝ)..x₁, density s) = 1 / Real.sqrt (2 * g) *
      ∫ s in (0 : ℝ)..x₁, Real.sqrt ((1 + curveIntegrand f.val.2 s ^ 2) / s) := by
  intro density
  have ratio {s : ℝ} (inside : s ∈ Ioo 0 x₁) :
      1 / Real.sqrt (2 * g) * descentIntegrand f s = density s := by
    have element := formula_10_84 down f (Ioo_subset_Icc_self inside) zero_le_one
    have speed := element.1.trans element.2
    rw [mul_one, mul_one] at speed
    unfold density
    rw [speed, Real.sqrt_mul (x := 2 * g) (by positivity), descentIntegrand,
      Real.sqrt_div' _ inside.1.le]
    ring
  constructor
  · apply ((descentIntegrable f (right_mem_Icc.mpr down.le)).const_mul
      (1 / Real.sqrt (2 * g))).congr_uIoo
    intro s member
    rw [uIoo_of_le down.le] at member
    exact ratio member
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le down.le
  exact fun _ member => (ratio member).symm

-- PDF 109:45–49. Along the graph dy/dt = f′(x) dx/dt.
-- Applying the arc element to the velocity gives ds/dt.
private theorem speedAlongGraph (motion : FrictionlessMotion g T x y vx vy)
    (graph : EqOn y (curveIntegrand f.val.1 ∘ x) (Icc 0 T))
    (forward : StrictMonoOn x (Icc 0 T)) {t : ℝ}
    (interior : t ∈ Ioo 0 T) (depth : x t ∈ Ioo 0 x₁) :
    Real.sqrt (vx t ^ 2 + vy t ^ 2) = graphSpeed (curveIntegrand f.val.2 (x t)) * vx t := by
  have member := Ioo_subset_Icc_self interior
  have inside := Ioo_subset_Icc_self depth
  obtain ⟨vertical, horizontal⟩ := motion.velocity t interior
  have derivative : HasDerivAt (curveIntegrand f.val.1) (curveIntegrand f.val.2 (x t)) (x t) := by
    rw [curveIntegrandAt _ inside]
    exact (f.property ⟨x t, inside⟩).hasDerivAt (Icc_mem_nhds depth.1 depth.2)
  have along := horizontal.congr_of_eventuallyEq
    (graph.symm.eventuallyEq_of_mem (Icc_mem_nhds interior.1 interior.2))
  have chain := along.unique (derivative.comp t vertical)
  have nonnegative : 0 ≤ vx t := by
    rw [← vertical.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc (interior.1.trans interior.2) t member)]
    exact forward.monotoneOn.derivWithin_nonneg
  rw [chain, graphArcElement, abs_of_nonneg nonnegative]

-- PDF 109:49–110:4. Dividing the arc element by the speed from
-- (10.83) gives dt. On the open descent interval this quotient
-- is nonsingular. Its primitive extends continuously to release.
theorem elapsedTimeOfDescent (gravity : 0 < g) (down : 0 < x₁) (duration : 0 < T)
    (motion : FrictionlessMotion g T x y vx vy)
    (start : x 0 = 0) (finish : x T = x₁) (verticalRest : vx 0 = 0)
    (horizontalRest : vy 0 = 0) (forward : StrictMonoOn x (Icc 0 T))
    (graph : EqOn y (curveIntegrand f.val.1 ∘ x) (Icc 0 T)) :
    IntervalIntegrable (descentIntegrand f) volume 0 x₁ ∧
    T = 1 / Real.sqrt (2 * g) *
      ∫ s in (0 : ℝ)..x₁, Real.sqrt ((1 + curveIntegrand f.val.2 s ^ 2) / s) := by
  have left := left_mem_Icc.mpr duration.le
  have right := right_mem_Icc.mpr duration.le
  have image : MapsTo x (Icc 0 T) (Icc 0 x₁) := by
    intro t member
    exact ⟨start ▸ forward.monotoneOn left member member.1,
      finish ▸ forward.monotoneOn member right member.2⟩
  have continuous := (descentTimeContinuous down g f).comp motion.depthContinuous image
  have unitRate (t : ℝ) (interior : t ∈ Ioo 0 T) :
      HasDerivAt (descentTime g f ∘ x) 1 t := by
    have member := Ioo_subset_Icc_self interior
    have depth : x t ∈ Ioo 0 x₁ :=
      ⟨start ▸ forward left member interior.1, finish ▸ forward member right interior.2⟩
    have speed := (formula_10_83 gravity motion start verticalRest horizontalRest member).2
    rw [speedAlongGraph motion graph forward interior depth] at speed
    have positive : 0 < Real.sqrt (2 * g * x t) :=
      Real.sqrt_pos.mpr (mul_pos (by positivity) depth.1)
    have rate := (descentTimeDerivative gravity f depth).comp t (motion.velocity t interior).1
    rw [div_mul_eq_mul_div, speed, div_self positive.ne'] at rate
    exact rate
  have elapsed := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f' := fun _ => 1) duration.le continuous unitRate intervalIntegrable_const
  refine ⟨descentIntegrable f (right_mem_Icc.mpr down.le), ?_⟩
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, Function.comp_apply,
    start, finish, descentTime, intervalIntegral.integral_same, mul_zero] at elapsed
  exact elapsed

abbrev TimeOfFrictionlessDescent := @formula_10_85

end
end Zorich.MathematicalAnalysis2.Chapter10
