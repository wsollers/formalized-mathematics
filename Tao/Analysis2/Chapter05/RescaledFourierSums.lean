import Tao.Analysis2.Chapter05.FourierProjection
import Tao.Analysis2.Chapter05.ContinuousAbsoluteFourier

/-! Exercise 5.5.6(a–b), PDF 124. Compress the period to one by
evaluating the input at Lx. Use this same substitution in the
coefficient integral and the residual energy. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Chapter03 Filter Topology Complex

variable {L : ℝ} {f : ℝ → ℂ}

def periodCoefficient (L : ℝ) (f : ℝ → ℂ) (n : ℤ) :=
  (1/(L:ℂ)) * complexDarbouxIntegral 0 L (fun x => f x * character (-n) (x/L))

def periodPartialSum (L : ℝ) (f : ℝ → ℂ) (N : ℕ) (x : ℝ) :=
  ∑ n ∈ frequencyBand N, periodCoefficient L f n * character n (x/L)

def rescaleInput (L : ℝ) (f : ℝ → ℂ) (x : ℝ) := f (L*x)

theorem rescaleContinuous (hp : Periodic L f) (hc : Continuous f) :
    ContinuousPeriodic (rescaleInput L f) := by
  refine ⟨⟨zero_lt_one,fun x => ?_⟩,hc.comp (continuous_const.mul continuous_id)⟩
  rw [rescaleInput,rescaleInput,mul_add,mul_one,hp.2]

def unitPeriodInput (periodic : Periodic L f) (continuous : Continuous f) :
    ContinuousPeriodicFunction :=
  ⟨rescaleInput L f, rescaleContinuous periodic continuous⟩

/-- The substitution x = Lt takes the unit interval onto [0,L].
The positive constant derivative contributes the factor L. -/
theorem dilateComplexArea {g : ℝ → ℂ} {z : ℂ} (positive : 0 < L)
    (area : ComplexArea 0 L g z) :
    ComplexArea 0 1 (fun t => (L : ℂ) * g (L*t)) z := by
  let dilation := fun t : ℝ => L*t
  have monotone : MonotoneOn dilation (Set.Icc 0 1) :=
    fun _ _ _ _ order => mul_le_mul_of_nonneg_left order positive.le
  have primitive : IntervalPrimitive 0 1 (fun _ => L) dilation := by
    intro t inside
    refine ⟨segmentAccumulation zero_lt_one inside, ?_⟩
    simpa only [dilation, mul_one] using ((hasDerivAt_id' t).const_mul L).hasDerivWithinAt
      (s := Set.Icc 0 1)
  have constant : ClosedIntervalArea (fun _ => L) 0 1 (L * (1 - 0)) := by
    rw [ClosedIntervalArea, if_pos zero_le_one]
    exact RiemannArea.constant zero_le_one L
  have image : ComplexArea (dilation 0) (dilation 1) g z := by simpa [dilation] using area
  simpa only [dilation, mul_comm _ (L : ℂ)] using
    p110_l36_increasing zero_le_one monotone primitive constant image

theorem periodCoefficientFormula (periodic : Periodic L f) (continuous : Continuous f) (n : ℤ) :
    periodCoefficient L f n = ContinuousFourierTransform (unitPeriodInput periodic continuous) n := by
  have product : Continuous (fun x => f x * character (-n) (x/L)) :=
    continuous.mul ((p113_l29 (-n)).2.comp (continuous_id.div_const _))
  have original := continuousComplexArea periodic.1.le product
  have scaled := dilateComplexArea periodic.1 original
  simp only [mul_div_cancel_left₀ _ periodic.1.ne'] at scaled
  have coefficient := (fourierCharacterArea (unitPeriodInput periodic continuous) n).scale (L : ℂ)
  rw [periodCoefficient, original.value, scaled.unique coefficient, one_div,
    inv_mul_cancel_left₀ (ofReal_ne_zero.mpr periodic.1.ne')]

theorem rescalePartialSum (periodic : Periodic L f) (continuous : Continuous f) (N : ℕ) (x : ℝ) :
    periodPartialSum L f N (L*x) =
      continuousFourierSum N (unitPeriodInput periodic continuous) x := by
  rw [periodPartialSum, continuousFourierSum, trigSumAt, mul_div_cancel_left₀ _ periodic.1.ne']
  simp_rw [periodCoefficientFormula periodic continuous]

theorem dilateRealIntegral {u : ℝ → ℝ} (positive : 0 < L) (continuous : Continuous u) :
    (∫ x in (0:ℝ)..L, u x) = L * ∫ t in (0:ℝ)..1, u (L*t) := by
  have realInput : Continuous (fun x => (u x : ℂ)) := continuous_ofReal.comp continuous
  have area := continuousComplexArea positive.le realInput
  rw [intervalIntegral.integral_ofReal] at area
  have scaled := (dilateComplexArea positive area).1
  simp only [ClosedIntervalArea, if_pos zero_le_one, mul_re, ofReal_re, ofReal_im, zero_mul,
    sub_zero] at scaled
  have composite : Continuous (fun t => u (L*t)) :=
    continuous.comp (continuous_const.mul continuous_id)
  exact scaled.lower.unique ((continuousComponentArea zero_le_one composite).scale L).lower

theorem rescaleEnergy (periodic : Periodic L f) (continuous : Continuous f) (N : ℕ) :
    (∫ x in (0:ℝ)..L, ‖f x - periodPartialSum L f N x‖^2) =
      L * ContinuousPeriodicNorm (projectionResidual N (unitPeriodInput periodic continuous)) ^ 2 := by
  have continuousSum : Continuous (periodPartialSum L f N) := by
    have formula : periodPartialSum L f N =
        fun x => trigSum N (periodCoefficient L f) (x/L) := by
      funext x
      rw [trigSumAt, periodPartialSum]
    rw [formula]
    exact (periodicTrigSum N _).2.comp (continuous_id.div_const _)
  have error : Continuous (fun x => ‖f x - periodPartialSum L f N x‖^2) :=
    (continuous.sub continuousSum).norm.pow 2
  rw [dilateRealIntegral periodic.1 error,
    (p111_l33 (projectionResidual N (unitPeriodInput periodic continuous)).property).2.1,
    squareIntegral]
  simp_rw [rescalePartialSum periodic continuous]
  rfl

theorem exercise_5_5_6_a (periodic : Periodic L f) (continuous : Continuous f) :
    Tendsto (fun N => ∫ x in (0:ℝ)..L, ‖f x - periodPartialSum L f N x‖^2) atTop (𝓝 0) := by
  simp_rw [rescaleEnergy periodic continuous]
  simpa using ((p120_l17 (unitPeriodInput periodic continuous)).pow 2).const_mul L

abbrev GeneralPeriodMeanSquareConvergence := @exercise_5_5_6_a

/-- Exercise 5.5.6(b), PDF 124. Use the single threshold for
the unit period at the argument x/L for every real x. -/
theorem exercise_5_5_6_b (periodic : Periodic L f) (continuous : Continuous f)
    (absolute : Summable (fun n => ‖periodCoefficient L f n‖)) :
    UniformLimitIn dist (periodPartialSum L f) f := by
  simp_rw [periodCoefficientFormula periodic continuous] at absolute
  have uniform := theorem_5_5_3 (unitPeriodInput periodic continuous) absolute
  intro ε positive
  obtain ⟨N, threshold, estimate⟩ := uniform ε positive
  refine ⟨N, threshold, fun n large x => ?_⟩
  have scaled := estimate n large (x/L)
  change dist (continuousFourierSum n (unitPeriodInput periodic continuous) (x/L))
    (rescaleInput L f (x/L)) < ε at scaled
  rwa [← rescalePartialSum periodic continuous, rescaleInput, mul_div_cancel₀ _ periodic.1.ne']
    at scaled

abbrev GeneralPeriodUniformConvergence := @exercise_5_5_6_b

end

end Tao.Analysis2.Chapter05
