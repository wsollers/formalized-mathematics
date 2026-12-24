import Tao.Analysis2.Chapter05.ComplexIntegration
import Tao.Analysis1.Chapter11.Substitution

/-! Remark 5.2.2 (PDF 110). Apply the Riemann integral rules of
Volume I separately to the components, with four products for
integration by parts. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Set Tao.Analysis1.Chapter11

variable {a b : ℝ} {f g F G : ℝ → ℂ} {u v : ℂ}

def ComplexPrimitive (a b : ℝ) (f F : ℝ → ℂ) :=
  Antiderivative (Icc a b) (fun t => (f t).re) (fun t => (F t).re) ∧
  Antiderivative (Icc a b) (fun t => (f t).im) (fun t => (F t).im)

theorem p110_l36_primitive (h : a < b) (hf : ComplexRI a b f u) (hc : ContinuousOn f (Icc a b)) :
    ∃ P, ComplexPrimitive a b f P ∧ ∀ x ∈ Icc a b, complexIntegral a x f = P x := by
  let P (x : ℝ) : ℂ :=
    ⟨primitive a (fun t => (f t).re) x,primitive a (fun t => (f t).im) x⟩
  refine ⟨P,⟨fun x hx => ?_,fun x hx => ?_⟩,fun x hx => ?_⟩
  · exact (theorem_11_9_1 h hf.1).2 x hx
      (Complex.continuous_re.continuousAt.comp_continuousWithinAt (hc x hx))
  · exact (theorem_11_9_1 h hf.2).2 x hx
      (Complex.continuous_im.continuousAt.comp_continuousWithinAt (hc x hx))
  · exact complexIntegralValue ⟨hf.1.restrict boxCC (Icc_subset_Icc le_rfl hx.2),
      hf.2.restrict boxCC (Icc_subset_Icc le_rfl hx.2)⟩

abbrev ComplexPrimitiveByIntegration := @p110_l36_primitive

theorem p110_l36_fundamental (h : a ≤ b) (hf : ComplexRI a b f u)
    (hd : ComplexPrimitive a b f F) : u = F b - F a :=
  Complex.ext (endDifference h hf.1 hd.1) (endDifference h hf.2 hd.2)

abbrev ComplexFundamentalTheorem := @p110_l36_fundamental

private theorem changeIntegralValue {f : ℝ → ℝ} {x y : ℝ}
    (h : RI (Icc a b) f x) (he : x = y) : RI (Icc a b) f y := he ▸ h

theorem p110_l36_parts (h : a ≤ b) (hf : ComplexRI a b f u) (hg : ComplexRI a b g v)
    (hF : ComplexPrimitive a b f F) (hG : ComplexPrimitive a b g G) :
    ∃ z, ComplexRI a b (f * G) z ∧ ComplexRI a b (F * g) (F b*G b - F a*G a - z) := by
  obtain ⟨r,hr,hr'⟩ := proposition_11_10_1 h hF.1 hG.1 hf.1 hg.1
  obtain ⟨s,hs,hs'⟩ := proposition_11_10_1 h hF.2 hG.2 hf.2 hg.2
  obtain ⟨t,ht,ht'⟩ := proposition_11_10_1 h hF.1 hG.2 hf.1 hg.2
  obtain ⟨w,hw,hw'⟩ := proposition_11_10_1 h hF.2 hG.1 hf.2 hg.1
  refine ⟨⟨r-s,t+w⟩,⟨hr.sub hs,ht.add hw⟩,?_,?_⟩
  · apply changeIntegralValue (hr'.sub hs')
    simp only [Complex.sub_re,Complex.mul_re]
    ring
  · apply changeIntegralValue (ht'.add hw')
    simp only [Complex.sub_im,Complex.mul_im]
    ring

abbrev ComplexIntegrationByParts := @p110_l36_parts

variable {φ D : ℝ → ℝ} {s : ℝ}

theorem p110_l36_increasing (h : a ≤ b) (hm : MonotoneOn φ (Icc a b))
    (hd : Antiderivative (Icc a b) D φ) (hD : RI (Icc a b) D s)
    (hf : ComplexRI (φ a) (φ b) f u) :
    ComplexRI a b (fun t => f (φ t) * (D t:ℂ)) u := by
  constructor
  · simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
      using! proposition_11_10_7 h hm hd hD hf.1
  · simpa only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add]
      using! proposition_11_10_7 h hm hd hD hf.2

abbrev ComplexIncreasingSubstitution := @p110_l36_increasing

theorem p110_l36_decreasing (h : a ≤ b) (hm : AntitoneOn φ (Icc a b))
    (hd : Antiderivative (Icc a b) D φ) (hD : RI (Icc a b) D s)
    (hf : ComplexRI (φ b) (φ a) f u) :
    ComplexRI a b (fun t => f (φ t) * (D t:ℂ)) (-u) := by
  constructor
  · simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
      Complex.neg_re] using! exercise_11_10_4 h hm hd hD hf.1
  · simpa only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,
      Complex.neg_im] using! exercise_11_10_4 h hm hd hD hf.2

abbrev ComplexDecreasingSubstitution := @p110_l36_decreasing

end

end Tao.Analysis2.Chapter05
