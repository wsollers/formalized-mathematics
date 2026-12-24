import Tao.Analysis2.Chapter03.SupportIntervals

/-! Definition 3.8.9 (PDF 73). The same supporting interval works
for every translate of the second factor. -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Set
open scoped Classical

variable {a b : ℝ} {f g : ℝ → ℝ}

def integrand (f g : ℝ → ℝ) (x y : ℝ) := f y * g (x-y)

def definition_3_8_9 (f g : ℝ → ℝ) (x : ℝ) :=
  if h : ∃ t, CompactArea (integrand f g x) t then h.choose else 0

abbrev DarbouxConvolution := definition_3_8_9

theorem p073_l43 (hf : Continuous f) (hg : Continuous g) (hs : SupportedOn a b f) (x : ℝ) :
    Continuous (integrand f g x) ∧ SupportedOn a b (integrand f g x) ∧
    CompactArea (integrand f g x) (DarbouxConvolution f g x) := by
  have continuous : Continuous (integrand f g x) :=
    hf.mul (hg.comp (continuous_const.sub continuous_id))
  have support : SupportedOn a b (integrand f g x) := fun y hy => by
    rw [integrand, hs y hy, zero_mul]
  obtain ⟨t, area⟩ := continuousIntervalArea (continuous.continuousOn (s := Icc a b))
  have existsArea : ∃ t, CompactArea (integrand f g x) t :=
    ⟨t, (compactAreaOn continuous support).mpr area⟩
  refine ⟨continuous, support, ?_⟩
  rw [DarbouxConvolution, definition_3_8_9, dif_pos existsArea]
  exact existsArea.choose_spec

abbrev ConvolutionIntegrandWellDefined := @p073_l43

theorem convolutionAreaOn (hf : Continuous f) (hg : Continuous g)
    (hs : SupportedOn a b f) (x : ℝ) :
    ClosedIntervalArea (integrand f g x) a b (DarbouxConvolution f g x) := by
  obtain ⟨continuous, support, value⟩ := p073_l43 hf hg hs x
  exact (compactAreaOn continuous support).mp value

end
end Tao.Analysis2.Chapter03
