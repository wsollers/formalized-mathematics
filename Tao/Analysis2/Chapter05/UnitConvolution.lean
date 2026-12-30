import Tao.Analysis2.Chapter05.ComplexArea
import Tao.Analysis2.Chapter03.ConvolutionDerivative

/-! Definition 5.4.2, PDF 116. For each x take the complex
Riemann integral over the closed unit interval. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

/-- The formula on the underlying functions, used when continuity
and periodicity are supplied as separate hypotheses. -/
def PeriodicConvolution (f g : ℝ → ℂ) (x : ℝ) : ℂ :=
  complexDarbouxIntegral 0 1 (fun t => f t * g (x - t))

def definition_5_4_2 (f g : ContinuousPeriodicFunction) : ℝ → ℂ :=
  PeriodicConvolution f.val g.val

abbrev ContinuousPeriodicConvolution := definition_5_4_2

variable {f g : ℝ → ℂ}

theorem convolutionIntegrand (hf : Continuous f) (hg : Continuous g) (x : ℝ) :
    Continuous (fun t => f t * g (x - t)) :=
  hf.mul (hg.comp (continuous_const.sub continuous_id))

theorem periodicConvolutionBridge (hf : Continuous f) (hg : Continuous g) (x : ℝ) :
    PeriodicConvolution f g x = ∫ t in (0 : ℝ)..1, f t * g (x - t) :=
  (continuousComplexArea zero_le_one (convolutionIntegrand hf hg x)).value

/-- Both components of the product have Darboux integrals. Thus the
integral in Definition 5.4.2 exists at every real argument. -/
theorem periodicConvolutionArea (f g : ContinuousPeriodicFunction) (x : ℝ) :
    ComplexArea 0 1 (fun t => f.val t * g.val (x - t))
      (ContinuousPeriodicConvolution f g x) := by
  unfold ContinuousPeriodicConvolution definition_5_4_2
  rw [periodicConvolutionBridge f.property.2 g.property.2]
  exact continuousComplexArea zero_le_one (convolutionIntegrand f.property.2 g.property.2 x)

/-- Exercise 5.4.1, PDF 119. A sufficiently large integer translate
of any point lies strictly to the right of the supporting interval. -/
theorem exercise_5_4_1 (periodic : Periodic 1 f)
    (supported : ∃ a b : ℝ, ∀ x ∉ Set.Icc a b, f x = 0) : f = 0 := by
  obtain ⟨a, b, vanishes⟩ := supported
  funext x
  obtain ⟨k, large⟩ := exists_int_gt (b - x)
  have beyond : b < x + k := by
    rw [add_comm]
    exact sub_lt_iff_lt_add.mp large
  have outside : x + k ∉ Set.Icc a b := fun inside => beyond.not_ge inside.2
  exact (p108_l29 periodic k x).symm.trans (vanishes _ outside)

abbrev CompactPeriodicVanishes := @exercise_5_4_1

/-- Remark 5.4.3, PDF 116. The two convolution domains have no
nonzero function in common. Rescaling the argument reduces any
positive period to the unit period in Exercise 5.4.1. -/
theorem remark_5_4_3 {L : ℝ} (periodic : Periodic L f)
    (supported : ∃ a b : ℝ, ∀ x ∉ Set.Icc a b, f x = 0) : f = 0 := by
  obtain ⟨a, b, vanishes⟩ := supported
  have positive : 0 < L := periodic.1
  let scaled := fun y : ℝ => f (y * L)
  have unit : Periodic 1 scaled := by
    refine ⟨zero_lt_one, fun y => ?_⟩
    unfold scaled
    rw [add_mul, one_mul, periodic.2]
  have zero : scaled = 0 := by
    apply exercise_5_4_1 unit
    refine ⟨a / L, b / L, fun y outside => vanishes _ ?_⟩
    intro inside
    exact outside ⟨(div_le_iff₀ positive).mpr inside.1, (le_div_iff₀ positive).mpr inside.2⟩
  funext x
  have atPoint := congrFun zero (x / L)
  simpa [scaled, div_mul_cancel₀ x positive.ne'] using atPoint

abbrev SeparateConvolutionDomains := @remark_5_4_3

open Chapter01 Chapter02 Set

/-- PDF 118, proof of Theorem 5.4.1. Translate a nearby pair by
the same integer so that both points fall in the compact interval. -/
theorem p118_l68 (periodic : ContinuousPeriodic f) : UniformContinuous f := by
  let interval := Icc (-1 : ℝ) 2
  have compact : CompactIn (dist : interval → interval → ℝ) :=
    (compactBridge _).mpr isCompact_Icc
  have restriction : ContinuousIn dist dist (fun x : interval => f x) :=
    continuousBridge.mpr (periodic.2.comp continuous_subtype_val)
  have uniform := (theorem_2_3_5 (distLaws _) (distLaws ℂ) compact _).mp restriction
  apply uniformBridge.mp
  intro ε positive
  obtain ⟨radius, radiusPositive, estimate⟩ := uniform ε positive
  refine ⟨min radius 1, lt_min radiusPositive zero_lt_one, fun x y close => ?_⟩
  obtain ⟨withinRadius, withinOne⟩ := lt_min_iff.mp close
  have lower := Int.fract_nonneg x
  have upper := Int.fract_lt_one x
  rw [Int.fract] at lower upper
  rw [Real.dist_eq, abs_lt] at withinOne
  have first : x - ⌊x⌋ ∈ interval := ⟨by linarith, by linarith⟩
  have second : y - ⌊x⌋ ∈ interval := ⟨by linarith, by linarith⟩
  have translated : dist (x - (⌊x⌋ : ℝ)) (y - ⌊x⌋) < radius := by
    rwa [dist_sub_right]
  rw [← p108_l29 periodic.1 (-⌊x⌋) x, ← p108_l29 periodic.1 (-⌊x⌋) y,
    Int.cast_neg, ← sub_eq_add_neg, ← sub_eq_add_neg]
  exact estimate ⟨_, first⟩ ⟨_, second⟩ translated

abbrev UniformContinuityOfPeriodicFunctions := @p118_l68

/-- Take a smaller radius for the two non-strict inequalities in
the printed proof and for the kernel's restriction δ < 1/2. -/
theorem periodicClosedModulus (periodic : ContinuousPeriodic f) {ε : ℝ} (positive : 0 < ε) :
    ∃ δ > 0, δ < 1/2 ∧ ∀ x y, |x - y| ≤ δ → ‖f x - f y‖ ≤ ε := by
  obtain ⟨radius, radiusPositive, close⟩ := uniformBridge.mpr (p118_l68 periodic) ε positive
  obtain ⟨δ, small, bound⟩ := exists_between
    (show 0 < min radius (1/2 : ℝ) from lt_min radiusPositive (by norm_num))
  obtain ⟨within, narrow⟩ := lt_min_iff.mp bound
  refine ⟨δ, small, narrow, fun x y near => ?_⟩
  rw [← dist_eq_norm]
  exact (close x y (by rw [Real.dist_eq]; exact near.trans_lt within)).le

open Chapter03

private theorem componentDifference {u v : ℂ} {K : ℝ}
    (first : ComplexArea 0 1 f u) (second : ComplexArea 0 1 g v)
    (bound : ∀ t, ‖f t - g t‖ ≤ K) : ‖u - v‖ ≤ K + K := by
  simp only [ComplexArea, remark_5_2_2, ClosedIntervalArea, if_pos zero_le_one] at first second
  have realBound : |u.re - v.re| ≤ K * (1 - 0) :=
    first.1.absDifference second.1 (fun t _ =>
      (Complex.abs_re_le_norm (f t - g t)).trans (bound t))
  have imaginaryBound : |u.im - v.im| ≤ K * (1 - 0) :=
    first.2.absDifference second.2 (fun t _ =>
      (Complex.abs_im_le_norm (f t - g t)).trans (bound t))
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simpa using add_le_add realBound imaginaryBound

/-- Exercise 5.4.2, PDF 120. Bound f and use the same radius
for all translated arguments of g. Each component of the integral
then changes by at most ε/4 on the interval of length one. -/
theorem exercise_5_4_2_hint (first : ContinuousPeriodic f) (second : ContinuousPeriodic g) :
    UniformContinuous (PeriodicConvolution f g) := by
  obtain ⟨M, positive, bounded⟩ := lemma_5_1_5_a first
  apply uniformBridge.mp
  intro ε tolerance
  obtain ⟨δ, small, _, close⟩ := periodicClosedModulus second
    (show 0 < ε / 4 / M by positivity)
  refine ⟨δ, small, fun x y near => ?_⟩
  have bound (t : ℝ) : ‖f t * g (x - t) - f t * g (y - t)‖ ≤ ε / 4 := by
    have translated : |(x - t) - (y - t)| ≤ δ := by
      rw [sub_sub_sub_cancel_right, ← Real.dist_eq]
      exact near.le
    rw [← mul_sub, norm_mul]
    apply (mul_le_mul_of_nonneg_right (bounded t) (norm_nonneg _)).trans
    rw [mul_comm]
    exact (le_div_iff₀ positive).mp (close _ _ translated)
  rw [dist_eq_norm]
  have area := periodicConvolutionArea ⟨f, first⟩ ⟨g, second⟩
  exact (componentDifference (area x) (area y) bound).trans_lt (by linarith)

abbrev ConvolutionUniformEstimate := @exercise_5_4_2_hint

end

end Tao.Analysis2.Chapter05
