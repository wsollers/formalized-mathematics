import Tao.Analysis2.Chapter03.Convolution
import Tao.Analysis2.Chapter03.BinomialRearrangement

/-! Lemma 3.8.13 (PDF 74–75). Triangular binomial sums and their integrals. -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Set Tao.Analysis1.Chapter11

variable {a b : ℝ} {f g : ℝ → ℝ}

theorem finiteSumIntegral (s : Finset ℕ) (F : ℕ → ℝ → ℝ) (C : ℕ → ℝ)
    (h : ∀ k, RI (Icc a b) (F k) (C k)) :
    RI (Icc a b) (fun y => ∑ k ∈ s, F k y) (∑ k ∈ s, C k) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact Has.zero (positiveId _) boxCC (fun _ _ => Finset.sum_empty)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem lemma_3_8_13 (hf : Continuous f) (hg : Continuous g) (hs : SupportedOn 0 1 f)
    (hp : PolynomialOn (Icc (-1) 1) g) : PolynomialOn (Icc 0 1) (Convolution f g) := by
  obtain ⟨n,c,hc⟩ := hp
  have h (k) : ∃ t, RI (Icc 0 1) (coefficientIntegrand f n c k) t := by
    apply corollary_11_5_2
    apply Continuous.continuousOn
    unfold coefficientIntegrand
    exact hf.mul (continuous_finsetSum _ fun j _ =>
      continuous_const.mul (continuous_id.neg.pow _))
  choose C hC using h
  refine ⟨n,C,fun x hx => (convolutionOn hf hg hs x).unique ?_⟩
  have hI := finiteSumIntegral (Finset.range (n+1))
    (fun k y => x^k * coefficientIntegrand f n c k y) (fun k => x^k * C k)
    (fun k => (hC k).scale (x^k))
  have he : expansion n C x = ∑ k ∈ Finset.range (n+1), x^k * C k :=
    Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [he]
  apply hI.congr
  intro y hy
  have hm : x-y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩
  rw [integrand,hc hm,p075_l03]

abbrev ConvolutionPolynomialOnUnitInterval := @lemma_3_8_13

end

end Tao.Analysis2.Chapter03
