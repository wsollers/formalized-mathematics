import Zorich.MathematicalAnalysis2.Chapter10.BrachistochroneBeyondMaximum

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Real MeasureTheory

-- PDF 113:15–16. Use arc length divided by 4r as parameter.
-- In (10.88) the tangent angle is t/2. Integration of the
-- speed 2r sin(t/2) gives s = 1 − cos(t/2) in these units.
def cycloidArcParameter (t : ℝ) := 1 - cos (t / 2)

def cycloidArcVelocity (r s : ℝ) : ℝ × ℝ :=
  (4 * r * (1 - s), 4 * r * √(1 - (1 - s) ^ 2))

def regularCycloidArc (r s : ℝ) : ℝ × ℝ :=
  ∫ u in (0 : ℝ)..s, cycloidArcVelocity r u

theorem regularCycloidDerivative (r s : ℝ) :
    HasDerivAt (regularCycloidArc r) (cycloidArcVelocity r s) s := by
  have smooth : Continuous (cycloidArcVelocity r) := by unfold cycloidArcVelocity; fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (smooth.intervalIntegrable 0 s)
    smooth.aestronglyMeasurable.stronglyMeasurableAtFilter smooth.continuousAt

theorem regularCycloidSmooth (r : ℝ) : ContDiff ℝ 1 (regularCycloidArc r) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun s => (regularCycloidDerivative r s).differentiableAt, ?_⟩
  rw [show deriv (regularCycloidArc r) = cycloidArcVelocity r from
    funext fun s => (regularCycloidDerivative r s).deriv]
  unfold cycloidArcVelocity
  fun_prop

theorem regularCycloidNonzero {r : ℝ} (radius : 0 < r) (s : ℝ) :
    deriv (regularCycloidArc r) s ≠ 0 := by
  rw [(regularCycloidDerivative r s).deriv]
  intro zero
  have first : 4 * r * (1 - s) = 0 := congrArg Prod.fst zero
  have depth := (mul_eq_zero.mp first).resolve_left (by positivity)
  have second : 4 * r * √(1 - (1 - s) ^ 2) = 0 := congrArg Prod.snd zero
  simp [depth, radius.ne'] at second

theorem cycloidArcAgreement (r : ℝ) {t : ℝ} (inside : t ∈ Icc 0 (2 * π)) :
    regularCycloidArc r (cycloidArcParameter t) = descentCycloid r t := by
  let F := fun u => regularCycloidArc r (cycloidArcParameter u) - descentCycloid r u
  have continuous : Continuous F := by
    have smooth := (regularCycloidSmooth r).continuous
    unfold F cycloidArcParameter descentCycloid
    fun_prop
  have derivative (u : ℝ) (hu : u ∈ Ioo 0 t) : HasDerivAt F 0 u := by
    have angle : u / 2 ∈ Icc 0 π := ⟨by linarith [hu.1], by linarith [hu.2, inside.2]⟩
    have positive := sin_nonneg_of_mem_Icc angle
    have parameter : HasDerivAt cycloidArcParameter (sin (u / 2) * (1 / 2)) u := by
      unfold cycloidArcParameter
      simpa using
        (((hasDerivAt_id' u).div_const 2).cos.const_sub (1 : ℝ))
    have chain := (regularCycloidDerivative r _).scomp u parameter
    have depth : HasDerivAt (fun v => r * (1 - cos v)) (r * sin u) u := by
      simpa using ((hasDerivAt_cos u).const_sub 1).const_mul r
    have across := ((hasDerivAt_id' u).sub (hasDerivAt_sin u)).const_mul r
    have difference := chain.sub (depth.prodMk across)
    have sine : √(1 - cos (u / 2) ^ 2) = sin (u / 2) := by
      rw [← sin_sq, sqrt_sq positive]
    have zero : (sin (u / 2) * (1 / 2)) • cycloidArcVelocity r (cycloidArcParameter u) -
        (r * sin u, r * (1 - cos u)) = (0 : ℝ × ℝ) := by
      have twice : 2 * (u / 2) = u := by ring
      ext <;> simp only [cycloidArcVelocity, cycloidArcParameter, sub_sub_cancel, sine,
        Prod.fst_sub, Prod.snd_sub, Prod.smul_mk, smul_eq_mul, Prod.fst_zero, Prod.snd_zero,
        show sin u = 2 * sin (u / 2) * cos (u / 2) by simpa only [twice] using sin_two_mul (u / 2),
        show cos u = 1 - 2 * sin (u / 2) ^ 2 by simpa only [twice] using cos_two_mul_eq_one_sub (u / 2)] <;> ring
    rw [zero] at difference
    exact difference
  have flat := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le inside.1
    continuous.continuousOn derivative (intervalIntegrable_const)
  have start : F 0 = 0 := by simp [F, regularCycloidArc, cycloidArcParameter, descentCycloid]
  rw [intervalIntegral.integral_zero, start, sub_zero] at flat
  exact sub_eq_zero.mp flat.symm

end
end Zorich.MathematicalAnalysis2.Chapter10
