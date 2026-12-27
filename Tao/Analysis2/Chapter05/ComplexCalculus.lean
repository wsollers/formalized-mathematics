import Tao.Analysis2.Chapter05.ComplexIntegration
import Tao.Analysis2.Chapter05.ComplexParts
import Tao.Analysis1.Chapter11.Substitution

/-! Remark 5.2.2 (PDF 110). Apply substitution to each component
of the complex integrand. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Set Tao.Analysis1.Chapter11

variable {a b : ℝ} {f : ℝ → ℂ} {u : ℂ}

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
