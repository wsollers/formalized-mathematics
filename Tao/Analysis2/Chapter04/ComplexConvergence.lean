import Tao.Analysis2.Chapter04.ComplexFunctionLimits
import Tao.Analysis2.Chapter04.ExponentialSeries

/-! PDF 100. Reduce ordered complex series to the real and imaginary parts. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Chapter01 Chapter03 Complex Filter Topology Tao.Analysis1.Chapter07

variable {u : ℕ → ℂ} {z : ℂ}

def complexSumsTo (u : ℕ → ℂ) (z : ℂ) :=
  Tendsto (fun k => ∑ i ∈ Finset.range k, u i) atTop (𝓝 z)

theorem p100_l53 (u : ℕ → ℂ) (z : ℂ) : complexSumsTo u z ↔
    SumsTo (fun n => (u n).re) z.re ∧ SumsTo (fun n => (u n).im) z.im := by
  rw [complexSumsTo,complexLimitByParts]
  simp only [Complex.re_sum,Complex.im_sum]
  rfl

abbrev ComplexSeriesByComponents := p100_l53

theorem complexTermsNull (h : complexSumsTo u z) :
    Tendsto (fun n => ‖u n‖) atTop (𝓝 0) := by
  unfold complexSumsTo at h
  have ht := ((h.comp (tendsto_add_atTop_nat 1)).sub h).norm
  simpa only [Function.comp_def,Finset.sum_range_succ,add_sub_cancel_left,sub_self,
    norm_zero,Pi.sub_apply] using ht

end

end Tao.Analysis2.Chapter04
