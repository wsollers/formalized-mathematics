import Tao.Analysis2.Chapter03.CompactSupport
import Tao.Analysis1.Chapter11.Substitution

/-! Definition 3.8.9 and Proposition 3.8.11 (PDF 73–74). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Chapter02 Set Tao.Analysis1.Chapter10 Tao.Analysis1.Chapter11
open scoped Classical

variable {a b c d : ℝ} {f g h : ℝ → ℝ}

def integrand (f g : ℝ → ℝ) (x y : ℝ) := f y * g (x-y)

def definition_3_8_9 (f g : ℝ → ℝ) (x : ℝ) :=
  if h : ∃ t, CompactIntegral (integrand f g x) t then h.choose else 0

abbrev Convolution := definition_3_8_9

theorem p073_l43 (hf : Continuous f) (hg : Continuous g) (hs : SupportedOn a b f) (x : ℝ) :
    Continuous (integrand f g x) ∧ SupportedOn a b (integrand f g x) ∧
    CompactIntegral (integrand f g x) (Convolution f g x) := by
  have hc : Continuous (integrand f g x) :=
    hf.mul (hg.comp (continuous_const.sub continuous_id))
  have hsup : SupportedOn a b (integrand f g x) := fun y hy => by
    rw [integrand,hs y hy,zero_mul]
  obtain ⟨t,ht⟩ := corollary_11_5_2 (hc.continuousOn (s := Icc a b))
  have he : ∃ t, CompactIntegral (integrand f g x) t := ⟨t,hc,a,b,hsup,ht⟩
  refine ⟨hc,hsup,?_⟩
  rw [Convolution,definition_3_8_9,dif_pos he]
  exact he.choose_spec

abbrev ConvolutionIntegrandWellDefined := @p073_l43

theorem convolutionOn (hf : Continuous f) (hg : Continuous g) (hs : SupportedOn a b f) (x : ℝ) :
    RI (Icc a b) (integrand f g x) (Convolution f g x) := by
  obtain ⟨hc,hsup,hI⟩ := p073_l43 hf hg hs x
  exact (compactIntegralOn hc hsup).mp hI

theorem enlargeToProperInterval (hs : CompactlySupported f) :
    ∃ a b, a < b ∧ SupportedOn a b f := by
  obtain ⟨a,b,h⟩ := hs
  exact ⟨a,max a b + 1,by linarith [le_max_left a b],
    supportEnlargement h (Icc_subset_Icc le_rfl (by linarith [le_max_right a b]))⟩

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

theorem proposition_3_8_11_a (hf : Continuous f) (hg : Continuous g)
    (hs : CompactlySupported f) (ht : CompactlySupported g) :
    Continuous (Convolution f g) ∧ CompactlySupported (Convolution f g) := by
  obtain ⟨M,hM,hm⟩ := (exercise_3_8_3 hf hs).1
  have hu := (exercise_3_8_3 hg ht).2
  obtain ⟨a,b,hab,hs⟩ := enlargeToProperInterval hs
  obtain ⟨c,d,ht⟩ := ht
  refine ⟨continuousBridge.mp ?_,a+c,b+d,convolutionSupport hf hg hs ht⟩
  intro x ε hε
  obtain ⟨η,hη,hsmall⟩ := exists_pos_mul_lt hε (M * (b-a))
  obtain ⟨δ,hδ,hb⟩ := hu _ hη
  refine ⟨δ,hδ,fun y hy => ?_⟩
  have hv (z) : |integrand f g y z - integrand f g x z| ≤ M*η := by
    rw [integrand,integrand,← mul_sub,abs_mul]
    have h₁ : RealDistance (y-z) (x-z) < δ := by
      simpa [RealDistance,p016_l14,Real.dist_eq] using hy
    exact mul_le_mul (hm z) (hb _ _ h₁).le (abs_nonneg _) hM.le
  have hi := (convolutionOn hf hg hs y).sub (convolutionOn hf hg hs x)
  have hl := (RIcc hab.le (-(M*η))).mono hi (fun z _ => (abs_le.mp (hv z)).1)
  have hr := hi.mono (RIcc hab.le (M*η)) (fun z _ => (abs_le.mp (hv z)).2)
  change |Convolution f g y - Convolution f g x| < ε
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

abbrev ContinuousCompactConvolution := @proposition_3_8_11_a
abbrev exercise_3_8_4_a := @proposition_3_8_11_a
abbrev VerifyConvolutionContinuity := @exercise_3_8_4_a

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
  obtain ⟨hk,_,hu⟩ := p073_l43 hg hf ht x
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
