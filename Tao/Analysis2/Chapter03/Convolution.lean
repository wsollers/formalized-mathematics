import Tao.Analysis2.Chapter03.CompactSupport
import Tao.Analysis2.Chapter03.ConvolutionLinearity

/-! Names for the compact convolution and its supporting interval (PDF 73–74). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

variable {a b : ℝ} {f g : ℝ → ℝ}

abbrev Convolution := DarbouxConvolution

theorem convolutionIntegral (hf : Continuous f) (hg : Continuous g)
    (hs : SupportedOn a b f) (x : ℝ) :
    CompactIntegral (integrand f g x) (Convolution f g x) :=
  (p073_l43 hf hg hs x).2.2

abbrev convolutionOn := @convolutionAreaOn
abbrev convolutionSupport := @darbouxConvolutionSupport

end

end Tao.Analysis2.Chapter03
