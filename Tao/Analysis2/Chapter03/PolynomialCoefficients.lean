import Tao.Analysis2.Chapter03.BinomialRearrangement
import Tao.Analysis2.Chapter03.ConvolutionLinearity

/-! Lemma 3.8.13 (PDF 74–75). Integrate the coefficient of each
power of x on the fixed supporting interval [0,1]. -/

namespace Tao.Analysis2.Chapter03

open Set

variable {a b : ℝ} {f g : ℝ → ℝ}

lemma finiteSumArea (ordered : a ≤ b) (s : Finset ℕ) (F : ℕ → ℝ → ℝ) (C : ℕ → ℝ)
    (areas : ∀ k, RiemannArea (F k) a b (C k)) :
    RiemannArea (fun y => ∑ k ∈ s, F k y) a b (∑ k ∈ s, C k) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact RiemannArea.zero ordered
  | insert i s fresh previous =>
    simp only [Finset.sum_insert fresh]
    exact (areas i).add previous

theorem lemma_3_8_13 (hf : Continuous f) (hg : Continuous g) (hs : SupportedOn 0 1 f)
    (hp : PolynomialOn (Icc (-1) 1) g) : PolynomialOn (Icc 0 1) (DarbouxConvolution f g) := by
  obtain ⟨n, c, expansionOn⟩ := hp
  have continuous (k) : ContinuousOn (coefficientIntegrand f n c k) (Icc 0 1) := by
    apply Continuous.continuousOn
    unfold coefficientIntegrand
    exact hf.mul (continuous_finsetSum _ fun j _ =>
      continuous_const.mul (continuous_id.neg.pow _))
  -- Choose every coefficient before the evaluation point x.
  choose C areas using fun k => continuousIntervalArea (continuous k)
  simp only [ClosedIntervalArea, if_pos zero_le_one] at areas
  refine ⟨n, C, fun x hx => ?_⟩
  have convolution := convolutionAreaOn hf hg hs x
  rw [ClosedIntervalArea, if_pos zero_le_one] at convolution
  have sum := finiteSumArea zero_le_one (Finset.range (n+1))
    (fun k y => x^k * coefficientIntegrand f n c k y) (fun k => x^k * C k)
    (fun k => (areas k).scaleContinuous (continuous k) (x^k))
  have coefficients : expansion n C x = ∑ k ∈ Finset.range (n+1), x^k * C k :=
    Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [coefficients]
  apply convolution.sameValue sum
  intro y hy
  have inside : x-y ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  rw [integrand, expansionOn inside, p075_l03]

abbrev ConvolutionPolynomialOnUnitInterval := @lemma_3_8_13

end Tao.Analysis2.Chapter03
