import Tao.Analysis2.Chapter03.Convolution
import Tao.Analysis1.Chapter11.Fundamental
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral

/-! Remark 3.8.12 (PDF 74). The text supplies no proof. We first identify the
compact Riemann integral using the two fundamental theorems, then interchange the
order of integration on the compact support of the double integrand. -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Set MeasureTheory Tao.Analysis1.Chapter10 Tao.Analysis1.Chapter11

variable {f g h : ℝ → ℝ} {A : ℝ}

theorem compactIntegralBridge (h : CompactIntegral f A) :
    A = ∫ t, f t := by
  obtain ⟨a,b,hab,hs⟩ := enlargeToProperInterval
    (show CompactlySupported f from ⟨h.2.choose,h.2.choose_spec.choose,
      h.2.choose_spec.choose_spec.1⟩)
  have hc := h.1
  have hd : Antiderivative (Icc a b) f (fun x => ∫ t in a..x, f t) := by
    intro x hx
    apply definition_10_1_1_iff.mpr
    refine ⟨hx,closedCluster hab hx,?_⟩
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).hasDerivWithinAt
  have he : (Icc a b).indicator f = f := by
    funext t
    by_cases ht : t ∈ Icc a b
    · exact indicator_of_mem ht f
    · exact (indicator_of_notMem ht f).trans (hs t ht).symm
  rw [theorem_11_9_4 hab ((compactIntegralOn hc hs).mp h) hd]
  simp only [intervalIntegral.integral_same,sub_zero,intervalIntegral.integral_of_le hab.le,
    ← integral_Icc_eq_integral_Ioc,← integral_indicator measurableSet_Icc,he]

theorem convolutionBridge (hf : Continuous f) (hg : Continuous g) (hs : CompactlySupported f)
    (x : ℝ) : Convolution f g x = ∫ y, f y * g (x-y) := by
  obtain ⟨a,b,hs⟩ := hs
  exact compactIntegralBridge (convolutionIntegral hf hg hs x)

/-- Identify the compact Darboux integral with the real-line integral on continuous
functions. This comparison transfers the reflection result to the earlier integral
representation still used in the approximation and derivative estimates. -/
theorem compactAreaBridge (h : CompactArea f A) : A = ∫ t, f t := by
  obtain ⟨a,b,proper,support⟩ := enlargeToProperInterval
    (show CompactlySupported f from ⟨h.2.choose, h.2.choose_spec.choose,
      h.2.choose_spec.choose_spec.1⟩)
  have hc := h.1
  have area := (compactAreaOn hc support).mp h
  rw [ClosedIntervalArea, if_pos proper.le] at area
  let primitive := fun x : ℝ => ∫ t in a..x, f t
  have slope (x : ℝ) (_ : x ∈ Icc a b) : HasDerivAt primitive (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have integral := RiemannArea.ofDerivativeOn proper hc.continuousOn slope
  rw [area.lower.unique integral.lower]
  have he : (Icc a b).indicator f = f := by
    funext t
    by_cases ht : t ∈ Icc a b
    · exact indicator_of_mem ht f
    · exact (indicator_of_notMem ht f).trans (support t ht).symm
  simp only [primitive, intervalIntegral.integral_same, sub_zero,
    intervalIntegral.integral_of_le proper.le, ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc, he]

theorem convolutionAgreement (hf : Continuous f) (hg : Continuous g) (hs : CompactlySupported f) :
    Convolution f g = DarbouxConvolution f g := by
  funext x
  rw [convolutionBridge hf hg hs x]
  obtain ⟨a, b, support⟩ := hs
  exact (compactAreaBridge (p073_l43 hf hg support x).2.2).symm

theorem convolutionCommutativeForEstimates (hf : Continuous f) (hg : Continuous g)
    (hs : CompactlySupported f) (ht : CompactlySupported g) :
    Convolution f g = Convolution g f := by
  rw [convolutionAgreement hf hg hs, convolutionAgreement hg hf ht]
  exact proposition_3_8_11_b hf hg hs ht

theorem remark_3_8_12_assoc (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hs : CompactlySupported f) (ht : CompactlySupported g) (hu : CompactlySupported h) :
    Convolution (Convolution f g) h = Convolution f (Convolution g h) := by
  obtain ⟨hfg,hfg'⟩ := convolutionRegularity hf hg hs ht
  have hgh := (convolutionRegularity hg hh ht hu).1
  funext z
  have hi : Integrable (Function.uncurry fun x y => f y * g (x-y) * h (z-x))
      ((volume : Measure ℝ).prod volume) := by
    apply Continuous.integrable_of_hasCompactSupport
    · unfold Function.uncurry
      fun_prop
    · obtain ⟨a,b,hs⟩ := hs
      obtain ⟨c,d,hu⟩ := hu
      apply HasCompactSupport.intro
        ((isCompact_Icc (a := z-d) (b := z-c)).prod (isCompact_Icc (a := a) (b := b)))
      rintro ⟨x,y⟩ hx
      by_cases hy : y ∈ Icc a b
      · have hn : z-x ∉ Icc c d := fun hm =>
          hx ⟨⟨by linarith [hm.2],by linarith [hm.1]⟩,hy⟩
        simp [Function.uncurry,hu _ hn]
      · simp [Function.uncurry,hs _ hy]
  rw [convolutionBridge hfg hh hfg' z,convolutionBridge hf hgh hs z]
  simp_rw [convolutionBridge hf hg hs,convolutionBridge hg hh ht,← integral_mul_const]
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  dsimp only
  rw [← integral_const_mul,eq_comm,← integral_sub_right_eq_self _ y]
  simp only [sub_sub_sub_cancel_right,mul_assoc]

abbrev ConvolutionAssociative := @remark_3_8_12_assoc

def measureConvolutionLeft (μ : Measure ℝ) (f : ℝ → ℝ) (x : ℝ) := ∫ t, f (x-t) ∂μ

def measureConvolutionRight (f : ℝ → ℝ) (μ : Measure ℝ) (x : ℝ) := ∫ t, f t ∂(μ.map (x-·))

theorem remark_3_8_12_dirac (f : ℝ → ℝ) :
    measureConvolutionLeft (Measure.dirac 0) f = f ∧
    measureConvolutionRight f (Measure.dirac 0) = f := by
  constructor <;> funext x
  · simp [measureConvolutionLeft]
  · rw [measureConvolutionRight,Measure.map_dirac' (show Measurable (fun t : ℝ => x-t) by fun_prop),integral_dirac,sub_zero]

abbrev PointMassConvolutionIdentity := remark_3_8_12_dirac

end

end Tao.Analysis2.Chapter03
