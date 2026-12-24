import Tao.Analysis2.Chapter03.CompactSupport
import Tao.Analysis2.Chapter03.ConvolutionLinearity

/-! The earlier integral representation used by several convolution estimates
(PDF 73–78). Definition 3.8.9 is in ConvolutionArea. -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Set Tao.Analysis1.Chapter11
open scoped Classical

variable {a b c d : ℝ} {f g : ℝ → ℝ}

def Convolution (f g : ℝ → ℝ) (x : ℝ) :=
  if h : ∃ t, CompactIntegral (integrand f g x) t then h.choose else 0

theorem convolutionIntegral (hf : Continuous f) (hg : Continuous g)
    (hs : SupportedOn a b f) (x : ℝ) :
    CompactIntegral (integrand f g x) (Convolution f g x) := by
  obtain ⟨hc,hsup,_⟩ := p073_l43 hf hg hs x
  obtain ⟨t,ht⟩ := corollary_11_5_2 (hc.continuousOn (s := Icc a b))
  have he : ∃ t, CompactIntegral (integrand f g x) t := ⟨t,hc,a,b,hsup,ht⟩
  rw [Convolution,dif_pos he]
  exact he.choose_spec

theorem convolutionOn (hf : Continuous f) (hg : Continuous g) (hs : SupportedOn a b f) (x : ℝ) :
    RI (Icc a b) (integrand f g x) (Convolution f g x) := by
  obtain ⟨hc,hsup,_⟩ := p073_l43 hf hg hs x
  exact (compactIntegralOn hc hsup).mp (convolutionIntegral hf hg hs x)

theorem convolutionSupport (hf : Continuous f) (hg : Continuous g)
    (hs : SupportedOn a b f) (ht : SupportedOn c d g) :
    SupportedOn (a+c) (b+d) (Convolution f g) := by
  intro x hx
  have hI := convolutionOn hf hg hs x
  apply hI.unique
  apply Has.zero hI.pos hI.box
  intro y hy
  have hn : x-y ∉ Icc c d := fun h => hx ⟨by linarith [hy.1,h.1],by linarith [hy.2,h.2]⟩
  rw [integrand,ht (x-y) hn,mul_zero]

theorem convolutionRegularity (hf : Continuous f) (hg : Continuous g)
    (hs : CompactlySupported f) (ht : CompactlySupported g) :
    Continuous (Convolution f g) ∧ CompactlySupported (Convolution f g) := by
  constructor
  · apply continuousFromIntegralBound hf hg hs ht
    intro a b hab supported x y K bound
    have hi := (convolutionOn hf hg supported y).sub (convolutionOn hf hg supported x)
    have hl := (RIcc hab.le (-K)).mono hi (fun z _ => (abs_le.mp (bound z)).1)
    have hr := hi.mono (RIcc hab.le K) (fun z _ => (abs_le.mp (bound z)).2)
    exact abs_le.mpr ⟨by linarith,hr⟩
  · obtain ⟨a,b,first⟩ := hs
    obtain ⟨c,d,second⟩ := ht
    exact ⟨a+c,b+d,convolutionSupport hf hg first second⟩

theorem exercise_3_8_5 (hf : Continuous f) (hg : Continuous g) (hs : SupportedOn 0 1 f)
    (hc : ∀ x ∈ Icc 0 2, g x = c) : ∃ t, ∀ x ∈ Icc 1 2, Convolution f g x = t := by
  obtain ⟨A,hA⟩ := corollary_11_5_2 (hf.continuousOn (s := Icc 0 1))
  refine ⟨c*A,fun x hx => (convolutionOn hf hg hs x).unique ((hA.scale c).congr ?_)⟩
  intro y hy
  rw [integrand,hc _ ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩,mul_comm]

abbrev ConstantConvolutionOnOverlap := @exercise_3_8_5

end

end Tao.Analysis2.Chapter03
