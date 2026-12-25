import Tao.Analysis2.Chapter03.PolynomialCoefficients
import Tao.Analysis2.Chapter03.PositiveArea

/-! The qualification at Lemma 3.8.13 (PDF 74). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Set Polynomial

theorem p074_l21 :
    ∃ f g, Continuous f ∧ SupportedOn 0 1 f ∧ Continuous g ∧ SupportedOn (-1) 1 g ∧
      PolynomialOn (Icc (-1) 1) g ∧ PolynomialOn (Icc 0 1) (DarbouxConvolution f g) ∧
      ¬ PolynomialOn (Icc 0 1)ᶜ (DarbouxConvolution f g) := by
  let f := ExtendByZero 0 1 (fun t => t*(1-t))
  let g := ExtendByZero (-1) 1 (kernelPower 1)
  have hf : Continuous f := lemma_3_8_16 (by fun_prop) (by norm_num) (by norm_num)
  have hg : Continuous g := continuousExtensionByZero (by norm_num)
    (by unfold kernelPower; fun_prop) (by norm_num [kernelPower]) (by norm_num [kernelPower])
  have hs : SupportedOn 0 1 f := fun x hx => indicator_of_notMem hx _
  have ht : SupportedOn (-1) 1 g := fun x hx => indicator_of_notMem hx _
  have hp : PolynomialOn (Icc (-1) 1) g := by
    refine polynomialBridge.mpr ⟨1-X^2,fun x hx => ?_⟩
    rw [show g x = kernelPower 1 x from indicator_of_mem hx _]
    simp [kernelPower]
  have polynomial := lemma_3_8_13 hf hg hs hp
  refine ⟨f,g,hf,hs,hg,ht,hp,polynomial,fun ho => ?_⟩
  obtain ⟨p,he⟩ := polynomialBridge.mp ho
  have hz : p = 0 := by
    apply eq_of_infinite_eval_eq
    apply (Icc_infinite (by norm_num : (3:ℝ) < 4)).mono
    intro x hx
    have hx' : x ∈ (Icc (0:ℝ) 1)ᶜ := fun h => by linarith [hx.1,h.2]
    have hx'' : x ∉ Icc (0+(-1):ℝ) (1+1) := fun h => by linarith [hx.1,h.2]
    exact (he hx').symm.trans ((darbouxConvolutionSupport hf hg hs ht x hx'').trans (eval_zero.symm))
  have hpos : 0 < DarbouxConvolution f g (-1/4) := by
    have area := convolutionAreaOn hf hg hs (-1/4)
    rw [ClosedIntervalArea, if_pos zero_le_one] at area
    refine area.positiveAt zero_lt_one (p073_l43 hf hg hs _).1.continuousOn ?_
      (show 1/4 ∈ Icc (0:ℝ) 1 by norm_num) ?_
    · intro y hy
      rw [integrand]
      apply mul_nonneg
      · rw [show f y = y*(1-y) from indicator_of_mem hy _]
        exact mul_nonneg hy.1 (sub_nonneg.mpr hy.2)
      · by_cases h : -1/4-y ∈ Icc (-1:ℝ) 1
        · rw [show g (-1/4-y) = kernelPower 1 (-1/4-y) from indicator_of_mem h _]
          exact kernelNonneg _ _ h
        · exact (ht _ h).symm.le
    · norm_num [integrand,f,g,ExtendByZero,remark_3_8_17,Set.indicator,kernelPower]
  have hn : -1/4 ∈ (Icc (0:ℝ) 1)ᶜ := by norm_num
  rw [he hn,hz] at hpos
  simp at hpos

abbrev ConvolutionNeedNotBePolynomialOutside := p074_l21

end

end Tao.Analysis2.Chapter03
