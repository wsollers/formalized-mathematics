import Tao.Analysis2.Chapter03.Convolution
import Tao.Analysis1.Chapter11.Fundamental
import Tao.Analysis2.Chapter03.DarbouxAssociativity

/-! Agreement of the two integral representations for the remaining
approximation and derivative estimates. The proof of Remark 3.8.12
on associativity is in DarbouxAssociativity. -/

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

theorem convolutionAgreement (hf : Continuous f) (hg : Continuous g) (hs : CompactlySupported f) :
    Convolution f g = DarbouxConvolution f g := by
  funext x
  exact (convolutionBridge hf hg hs x).trans (convolutionAreaBridge hf hg hs x).symm

theorem convolutionCommutativeForEstimates (hf : Continuous f) (hg : Continuous g)
    (hs : CompactlySupported f) (ht : CompactlySupported g) :
    Convolution f g = Convolution g f := by
  rw [convolutionAgreement hf hg hs, convolutionAgreement hg hf ht]
  exact proposition_3_8_11_b hf hg hs ht

end
end Tao.Analysis2.Chapter03
