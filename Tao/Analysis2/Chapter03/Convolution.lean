import Tao.Analysis2.Chapter03.CompactSupport
import Tao.Analysis2.Chapter03.ConvolutionContinuity
import Tao.Analysis1.Chapter11.Substitution

/-! Proposition 3.8.11 (PDF 73–74). The following estimates still use the
earlier Riemann integral. Definition 3.8.9 is in ConvolutionArea. -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Chapter02 Set Tao.Analysis1.Chapter10 Tao.Analysis1.Chapter11
open scoped Classical

variable {a b c d : ℝ} {f g h : ℝ → ℝ}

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

theorem proposition_3_8_11_b (hf : Continuous f) (hg : Continuous g)
    (hs : CompactlySupported f) (ht : CompactlySupported g) :
    Convolution f g = Convolution g f := by
  obtain ⟨a,b,hab,hs⟩ := enlargeToProperInterval hs
  obtain ⟨c,d,ht⟩ := ht
  funext x
  have hI := convolutionOn hf hg hs x
  let φ (y : ℝ) := x-y
  have hlt : x-b < x-a := by linarith
  have hm : AntitoneOn φ (Icc (x-b) (x-a)) := fun _ _ _ _ h => sub_le_sub_left h x
  have hd : Antiderivative (Icc (x-b) (x-a)) (fun _ => -1) φ := by
    intro y hy
    exact definition_10_1_1_iff.mpr ⟨hy,closedCluster hlt hy,
      ((hasDerivAt_id' y).const_sub x).hasDerivWithinAt⟩
  have hI' : RI (Icc (φ (x-a)) (φ (x-b))) (integrand f g x) (Convolution f g x) := by
    simpa [φ] using hI
  have hr := (exercise_11_10_4 hlt.le hm hd (RIcc hlt.le (-1)) hI').neg
  rw [neg_neg] at hr
  have hk := (p073_l43 hg hf ht x).1
  have hu := convolutionIntegral hg hf ht x
  have hu' : SupportedOn (x-b) (x-a) (integrand g f x) := by
    intro y hy
    have hn : x-y ∉ Icc a b := fun h => hy ⟨by linarith [h.2],by linarith [h.1]⟩
    rw [integrand,hs _ hn,mul_zero]
  apply compactIntegralUnique _ hu
  apply (compactIntegralOn hk hu').mpr
  apply hr.congr
  intro y _
  simp [integrand,φ,mul_comm]

abbrev ConvolutionCommutative := @proposition_3_8_11_b
abbrev exercise_3_8_4_b := @proposition_3_8_11_b
abbrev VerifyConvolutionCommutativity := @exercise_3_8_4_b

theorem proposition_3_8_11_c (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hs : CompactlySupported f) (r : ℝ) :
    Convolution f (g+h) = Convolution f g + Convolution f h ∧
    Convolution f (fun x => r*g x) = Convolution (fun x => r*f x) g ∧
    Convolution (fun x => r*f x) g = fun x => r * Convolution f g x := by
  obtain ⟨a,b,hs⟩ := hs
  have hsf : SupportedOn a b (fun x => r*f x) := fun x hx => by simp [hs x hx]
  have hr (x) := convolutionOn (continuous_const.mul hf) hg hsf x
  refine ⟨?_,?_,?_⟩ <;> funext x
  · apply (convolutionOn hf (hg.add hh) hs x).unique
    exact ((convolutionOn hf hg hs x).add (convolutionOn hf hh hs x)).congr
      (fun y _ => by simp [integrand,mul_add])
  · apply (convolutionOn hf (continuous_const.mul hg) hs x).unique
    exact (hr x).congr (fun y _ => by simp only [integrand,Pi.mul_apply]; ring)
  · apply (hr x).unique
    exact ((convolutionOn hf hg hs x).scale r).congr (fun y _ => by simp [integrand,mul_assoc])

abbrev ConvolutionLinear := @proposition_3_8_11_c
abbrev exercise_3_8_4_c := @proposition_3_8_11_c
abbrev VerifyConvolutionLinearity := @exercise_3_8_4_c

theorem exercise_3_8_5 (hf : Continuous f) (hg : Continuous g) (hs : SupportedOn 0 1 f)
    (hc : ∀ x ∈ Icc 0 2, g x = c) : ∃ t, ∀ x ∈ Icc 1 2, Convolution f g x = t := by
  obtain ⟨A,hA⟩ := corollary_11_5_2 (hf.continuousOn (s := Icc 0 1))
  refine ⟨c*A,fun x hx => (convolutionOn hf hg hs x).unique ((hA.scale c).congr ?_)⟩
  intro y hy
  rw [integrand,hc _ ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩,mul_comm]

abbrev ConstantConvolutionOnOverlap := @exercise_3_8_5

end

end Tao.Analysis2.Chapter03
