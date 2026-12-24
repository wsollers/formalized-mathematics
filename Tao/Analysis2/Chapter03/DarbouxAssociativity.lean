import Tao.Analysis2.Chapter03.ConvolutionLinearity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral

/-! Remark 3.8.12 (PDF 74). The text supplies no proof. We first identify the
compact Riemann integral using the two fundamental theorems, then interchange the
order of integration on the compact support of the double integrand. -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Set MeasureTheory

variable {f g h : ℝ → ℝ} {A : ℝ}

/-- The compact Darboux integral and the integral on ℝ agree on continuous
compactly supported functions by evaluating a common primitive. -/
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

theorem convolutionAreaBridge (hf : Continuous f) (hg : Continuous g)
    (hs : CompactlySupported f) (x : ℝ) :
    DarbouxConvolution f g x = ∫ y, f y * g (x-y) := by
  obtain ⟨a, b, support⟩ := hs
  exact compactAreaBridge (p073_l43 hf hg support x).2.2

theorem remark_3_8_12_assoc (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hs : CompactlySupported f) (ht : CompactlySupported g) (hu : CompactlySupported h) :
    DarbouxConvolution (DarbouxConvolution f g) h = DarbouxConvolution f (DarbouxConvolution g h) := by
  obtain ⟨hfg,hfg'⟩ := proposition_3_8_11_a hf hg hs ht
  have hgh := (proposition_3_8_11_a hg hh ht hu).1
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
  rw [convolutionAreaBridge hfg hh hfg' z,convolutionAreaBridge hf hgh hs z]
  simp_rw [convolutionAreaBridge hf hg hs,convolutionAreaBridge hg hh ht,← integral_mul_const]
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
