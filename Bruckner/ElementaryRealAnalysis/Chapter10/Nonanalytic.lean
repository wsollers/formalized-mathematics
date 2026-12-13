import Bruckner.ElementaryRealAnalysis.Chapter07.QuotientExercises
import Bruckner.ElementaryRealAnalysis.Chapter10.TaylorGerms
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.InnerProductSpace.NormPow

/-! §10.5.2. Missing derivatives obstruct analytic expansions. For the
reciprocal even the choice of an arbitrary value at the pole cannot help. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter10

open Filter Set
open scoped Topology

theorem p643_l05 :
    ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 ∧ ¬ RealAnalyticAt abs 0 :=
  ⟨not_differentiableAt_abs_zero, fun h => not_differentiableAt_abs_zero h.differentiableAt⟩

abbrev AbsoluteValueIsNotAnalyticAtZero := p643_l05

theorem p643_l06 {f : ℝ → ℝ} (hf : ∀ x ≠ 1, f x = 1 / (1 - x)) :
    ¬ ContinuousAt f 1 ∧ ¬ DifferentiableAt ℝ f 1 ∧ ¬ RealAnalyticAt f 1 := by
  have h : ¬ ContinuousAt f 1 := by
    intro hc
    have ht : Tendsto (fun x : ℝ => (1 - x) * f x) (𝓝[≠] 1) (𝓝 0) := by
      have hp : ContinuousAt (fun x : ℝ => (1 - x) * f x) 1 :=
        (continuousAt_const.sub continuousAt_id).mul hc
      simpa only [sub_self, zero_mul] using (hp.continuousWithinAt (s := {1}ᶜ)).tendsto
    apply zero_ne_one (α := ℝ)
    refine tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    change x ≠ 1 at hx
    rw [hf x hx, one_div, mul_inv_cancel₀ (sub_ne_zero.mpr hx.symm)]
  exact ⟨h, fun hd => h hd.continuousAt, fun ha => h ha.continuousAt⟩

abbrev NoAnalyticExtensionThroughTheGeometricPole := @p643_l06

private theorem signedSquare (x : ℝ) :
    HasDerivAt (fun y : ℝ => y * |y|) (2 * |x|) x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · apply ((hasDerivAt_id' x).fun_mul (hasDerivAt_abs_neg h)).congr_deriv
    rw [abs_of_neg h]
    ring
  · simpa using Chapter07.exercise_7_2_3_a
  · apply ((hasDerivAt_id' x).fun_mul (hasDerivAt_abs_pos h)).congr_deriv
    rw [abs_of_pos h]
    ring

theorem p643_l07 :
    let f := fun x : ℝ => |x| ^ 3
    HasDerivAt f 0 0 ∧ HasDerivAt (deriv f) 0 0 ∧
      ¬ DifferentiableAt ℝ (deriv (deriv f)) 0 ∧ ¬ RealAnalyticAt f 0 := by
  intro f
  have h₁ (x : ℝ) : HasDerivAt f (3 * (x * |x|)) x := by
    have hd := hasDerivAt_abs_rpow x (by norm_num : (1 : ℝ) < 3)
    rw [show (3 : ℝ) - 2 = 1 by norm_num, Real.rpow_one] at hd
    simpa only [f, Real.rpow_ofNat, mul_assoc, mul_comm, mul_left_comm] using hd
  have h₂ (x : ℝ) : HasDerivAt (deriv f) (6 * |x|) x := by
    rw [show deriv f = fun y => 3 * (y * |y|) from funext fun y => (h₁ y).deriv]
    apply ((signedSquare x).const_mul 3).congr_deriv
    ring
  have h₃ : ¬ DifferentiableAt ℝ (deriv (deriv f)) 0 := by
    rw [show deriv (deriv f) = fun y => 6 * |y| from funext fun y => (h₂ y).deriv]
    intro h
    apply not_differentiableAt_abs_zero
    have he : (fun y : ℝ => (1 / 6 : ℝ) * (6 * |y|)) = abs := by
      funext y
      ring
    rw [← he]
    exact h.const_mul (1 / 6)
  exact ⟨by simpa using h₁ 0, by simpa using h₂ 0, h₃,
    fun h => h₃ (AnalyticAt.deriv (AnalyticAt.deriv h)).differentiableAt⟩

abbrev AbsoluteCubeHasTwoButNotThreeDerivativesAtZero := p643_l07

end Bruckner.ElementaryRealAnalysis.Chapter10
