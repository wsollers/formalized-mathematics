import Tao.Analysis2.Chapter03.ConvolutionAssociativity
import Tao.Analysis2.Chapter03.KernelMass

/-! Lemma 3.8.14 and Exercise 3.8.6(b) (PDF 75, 78). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Set Tao.Analysis1.Chapter11

variable {a b ε δ M A B : ℝ} {f g : ℝ → ℝ}

theorem splitAtRadius (hf : Continuous f) (hr : RI (Icc (-1) 1) f A)
    (hδ : 0 < δ) (hd : δ < 1) :
    ∃ l m r, RI (Icc (-1) (-δ)) f l ∧ RI (Icc (-δ) δ) f m ∧
      RI (Icc δ 1) f r ∧ l + m + r = A := by
  obtain ⟨l,hl⟩ := corollary_11_5_2 (hf.continuousOn (s := Icc (-1) (-δ)))
  obtain ⟨m,hm⟩ := corollary_11_5_2 (hf.continuousOn (s := Icc (-δ) δ))
  obtain ⟨r,hr'⟩ := corollary_11_5_2 (hf.continuousOn (s := Icc δ 1))
  exact ⟨l,m,r,hl,hm,hr',((RI.append hl hm (by linarith) (by linarith)).append
    hr' (by linarith) hd.le).unique hr⟩

private theorem massForConvolutionEstimate (hg : ApproximateIdentity ε δ g) :
    ∃ m, RI (Icc (-δ) δ) g m ∧ 1 - 2*ε ≤ m ∧ m ≤ 1 := by
  obtain ⟨hε,hδ,hd,hs,hp,hc,hI,ht⟩ := hg
  have h := (compactIntegralOn hc hs).mp hI
  obtain ⟨l,m,r,hl,hm,hr,he⟩ := splitAtRadius hc h hδ hd
  have hu : m ≤ 1 := RI.subinterval h hm (Icc_subset_Icc (neg_le_neg hd.le) hd.le) hp
  have hl' := hl.mono (RIcc (neg_le_neg hd.le) ε) (fun x hx =>
    (le_abs_self _).trans (ht x (by linarith [hx.2,neg_le_abs x])
      (abs_le.mpr ⟨hx.1,by linarith [hx.2]⟩)))
  have hr' := hr.mono (RIcc hd.le ε) (fun x hx =>
    (le_abs_self _).trans (ht x (hx.1.trans (le_abs_self _))
      (abs_le.mpr ⟨by linarith [hx.1],hx.2⟩)))
  exact ⟨m,hm,by linarith [mul_pos hε hδ],hu⟩

theorem absoluteIntegralBound (h : RI (Icc a b) f A) (k : RI (Icc a b) g B)
    (hv : ∀ y ∈ Icc a b, |f y| ≤ g y) : |A| ≤ B := by
  apply abs_le.mpr
  exact ⟨k.neg.mono h (fun y hy => (abs_le.mp (hv y hy)).1),
    h.mono k (fun y hy => (abs_le.mp (hv y hy)).2)⟩

theorem lemma_3_8_14 (hf : Continuous f) (hs : SupportedOn 0 1 f)
    (hM : 0 < M) (hb : ∀ x, |f x| ≤ M)
    (hu : ∀ x y, |x-y| < δ → |f x - f y| < ε)
    (hg : ApproximateIdentity ε δ g) (x : ℝ) :
    |Convolution f g x - f x| ≤ (1 + 4*M)*ε := by
  obtain ⟨m,hm,hm₁,hm₂⟩ := massForConvolutionEstimate hg
  obtain ⟨hε,hδ,hd,hsg,hp,hc,hI,ht⟩ := hg
  rw [convolutionCommutativeForEstimates hf hc ⟨0,1,hs⟩ ⟨-1,1,hsg⟩]
  have hc' := (p073_l43 hc hf hsg x).1
  obtain ⟨l,u,r,hl,hu',hr,he⟩ := splitAtRadius hc' (convolutionOn hc hf hsg x) hδ hd
  have htail (y : ℝ) (hr : δ ≤ |y|) (hy : |y| ≤ 1) : |integrand g f x y| ≤ M*ε := by
    rw [integrand,abs_mul,mul_comm M]
    exact mul_le_mul (ht y hr hy) (hb _) (abs_nonneg _) hε.le
  have hl' := absoluteIntegralBound hl (RIcc (neg_le_neg hd.le) (M*ε)) (fun y hy =>
    htail y (by linarith [hy.2,neg_le_abs y]) (abs_le.mpr ⟨hy.1,by linarith [hy.2]⟩))
  have hr' := absoluteIntegralBound hr (RIcc hd.le (M*ε)) (fun y hy =>
    htail y (hy.1.trans (le_abs_self _)) (abs_le.mpr ⟨by linarith [hy.1],hy.2⟩))
  have he' (y : ℝ) (hy : y ∈ Ioo (-δ) δ) : |f (x-y) - f x| ≤ ε := by
    apply le_of_lt
    apply hu
    rw [sub_right_comm,sub_self,zero_sub,abs_neg]
    exact abs_lt.mpr hy
  have hm' : |u - f x * m| ≤ ε*m := by
    apply absoluteIntegralBound (hu'.sub (hm.scale (f x))) (hm.scale ε)
    intro y hy
    have hn := hp y ⟨by linarith [hy.1],by linarith [hy.2]⟩
    have hle : |f (x-y) - f x| ≤ ε := by
      apply le_on_closure (g := fun _ => ε) (f := fun z => |f (x-z)-f x|) he'
        (by fun_prop) continuousOn_const
      rwa [closure_Ioo (show -δ ≠ δ by linarith)]
    change |g y * f (x-y) - f x * g y| ≤ ε * g y
    rw [mul_comm (g y),← sub_mul,abs_mul,abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_right hle hn
  have hcenter : |f x - f x*m| ≤ M*(2*ε) := by
    rw [show f x - f x*m = f x * (1-m) by ring,abs_mul,abs_of_nonneg (sub_nonneg.mpr hm₂)]
    exact mul_le_mul (hb _) (by linarith) (by linarith) hM.le
  have hsmall := mul_nonneg (mul_nonneg hM.le hε.le) hδ.le
  have ha := mul_le_of_le_one_right hε.le hm₂
  obtain ⟨h₀,h₁⟩ := abs_le.mp hl'
  obtain ⟨h₀,h₁⟩ := abs_le.mp hr'
  obtain ⟨h₀,h₁⟩ := abs_le.mp hm'
  obtain ⟨h₀,h₁⟩ := abs_le.mp hcenter
  exact abs_le.mpr ⟨by linarith,by linarith⟩

abbrev ApproximateConvolutionError := @lemma_3_8_14
abbrev exercise_3_8_6_b := @lemma_3_8_14
abbrev VerifyApproximateConvolutionError := @exercise_3_8_6_b

end

end Tao.Analysis2.Chapter03
