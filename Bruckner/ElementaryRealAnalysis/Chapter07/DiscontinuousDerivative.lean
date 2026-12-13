import Bruckner.ElementaryRealAnalysis.Chapter02.ConvergenceExercises
import Bruckner.ElementaryRealAnalysis.Chapter05.IntermediateValues
import Bruckner.ElementaryRealAnalysis.Chapter07.Derivative
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp

/-! §7.4. The quadratic factor controls the central difference quotient
but not the derivative along the reciprocals of multiples of π. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Set Real Filter
open scoped Topology

noncomputable section

def example_7_17_function (x : ℝ) := x ^ 2 * sin (1 / x)

abbrev QuadraticSineWave := example_7_17_function

theorem p443_l24 :
    QuadraticSineWave 0 = 0 ∧ (∀ x, |QuadraticSineWave x| ≤ x ^ 2) ∧
      HasDerivAt QuadraticSineWave 0 0 := by
  have h (x : ℝ) : |QuadraticSineWave x| ≤ x ^ 2 := by
    rw [QuadraticSineWave, example_7_17_function, abs_mul, abs_of_nonneg (sq_nonneg x)]
    exact mul_le_of_le_one_right (sq_nonneg x) (abs_sin_le_one _)
  obtain ⟨hz, hd⟩ := example_7_5 (Eventually.of_forall h)
  exact ⟨hz, h, hd⟩

abbrev QuadraticSineWaveTrappedAtZero := p443_l24

theorem p443_l32 {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt QuadraticSineWave (-cos (1 / x) + 2 * x * sin (1 / x)) x := by
  have hs := ((hasDerivAt_const x (1 : ℝ)).fun_div (hasDerivAt_id' x) hx).sin
  refine ((example_7_2 x).2.fun_mul hs).congr_deriv ?_
  field_simp <;> ring

abbrev QuadraticSineWaveDerivativeAwayFromZero := @p443_l32

theorem p444_l04 {x : ℝ} (hx : x ≠ 0) : ContinuousAt (deriv QuadraticSineWave) x := by
  have hi : ContinuousAt (fun y : ℝ => 1 / y) x :=
    continuousAt_const.div continuousAt_id hx
  have hc : ContinuousAt (fun y => -cos (1 / y) + 2 * y * sin (1 / y)) x :=
    (Real.continuous_cos.continuousAt.comp hi).neg.add
      ((continuousAt_const.mul continuousAt_id).mul (Real.continuous_sin.continuousAt.comp hi))
  apply hc.congr
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  exact (p443_l32 hy).deriv.symm

abbrev WaveDerivativeContinuousAwayFromZero := @p444_l04

def p444_l07 (n : ℕ) : ℝ := 1 / (↑(n + 1) * π)

abbrev ReciprocalPiSample := p444_l07

theorem p444_l06 :
    Tendsto ReciprocalPiSample atTop (𝓝[≠] 0) ∧
    ∀ n : ℕ, cos (1 / ReciprocalPiSample n) = (-1 : ℝ) ^ (n + 1) ∧
      deriv QuadraticSineWave (ReciprocalPiSample n) = -((-1 : ℝ) ^ (n + 1)) := by
  have hp (n : ℕ) : 0 < ReciprocalPiSample n :=
    one_div_pos.mpr (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) pi_pos)
  constructor
  · apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(tendsto_add_atTop_iff_nat (f := fun n : ℕ => 1 / ((n : ℝ) * π)) 1).mpr ?_,
      Eventually.of_forall fun n => (hp n).ne'⟩
    simpa only [one_div, Pi.inv_def] using
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const pi_pos).inv_tendsto_atTop
  · intro n
    rw [(p443_l32 (hp n).ne').deriv]
    constructor <;> simp only [ReciprocalPiSample, p444_l07, one_div_one_div,
      cos_nat_mul_pi, sin_nat_mul_pi, mul_zero, add_zero]

abbrev AlternatingWaveSlopesOnReciprocalPiSequence := p444_l06

theorem exercise_7_4_1 :
    DifferentiableOn ℝ QuadraticSineWave {0}ᶜ ∧
      ¬ ∃ L : ℝ, Tendsto (deriv QuadraticSineWave) (𝓝[≠] 0) (𝓝 L) := by
  refine ⟨fun _ hy => (p443_l32 hy).differentiableAt.differentiableWithinAt, ?_⟩
  rintro ⟨L, hL⟩
  refine Chapter02.exercise_2_4_10 ⟨-L, (hL.comp p444_l06.1).neg.congr' ?_⟩
  exact Eventually.of_forall fun n => by
    change -deriv QuadraticSineWave (ReciprocalPiSample n) = _
    rw [(p444_l06.2 n).2, neg_neg]

abbrev DerivativeWithoutPuncturedLimit := exercise_7_4_1

theorem example_7_17 :
    Differentiable ℝ QuadraticSineWave ∧
      ∀ x : ℝ, ContinuousAt (deriv QuadraticSineWave) x ↔ x ≠ 0 := by
  constructor
  · intro x
    by_cases hx : x = 0
    · subst x
      exact p443_l24.2.2.differentiableAt
    exact (p443_l32 hx).differentiableAt
  · intro x
    refine ⟨fun hc hx => ?_, p444_l04⟩
    subst x
    exact exercise_7_4_1.2 ⟨_, hc.tendsto.mono_left nhdsWithin_le_nhds⟩

abbrev EverywhereDifferentiableExactlyOneDerivativeDiscontinuity := example_7_17

theorem p444_l24 {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    Chapter05.IntermediateValueOn (deriv f) univ := by
  exact Chapter05.p328_l11 ordConnected_univ fun x _ => (hf x).hasDerivAt.hasDerivWithinAt

abbrev DerivativeRetainsIntermediateValues := @p444_l24

end
end Bruckner.ElementaryRealAnalysis.Chapter07
