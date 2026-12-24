import Tao.Analysis2.Chapter03.ApproximationBound
import Tao.Analysis2.Chapter03.PolynomialCoefficients
import Tao.Analysis2.Chapter03.NormalizedKernel

/-! Theorem 3.8.3 (PDF 72), Corollaries 3.8.15–19 and the final rescaling (PDF 75–77). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Set Polynomial

variable {a b ε : ℝ} {f : ℝ → ℝ}

theorem corollary_3_8_15 (hf : Continuous f) (hs : SupportedOn 0 1 f) (hε : 0 < ε) :
    ∃ P, PolynomialOn (Icc 0 1) P ∧ ∀ x ∈ Icc 0 1, |P x - f x| ≤ ε := by
  obtain ⟨⟨M,hM,hb⟩,hu⟩ := exercise_3_8_3 hf ⟨0,1,hs⟩
  let η := ε/(1+4*M)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ,hδ,h⟩ := hu _ hη
  obtain ⟨g,hg,hp⟩ := kernelForConvolution hη (lt_min hδ (by norm_num : (0:ℝ) < 1/2))
    (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
  have polynomial := lemma_3_8_13 hf hg.2.2.2.2.2.1 hs hp
  rw [← convolutionAgreement hf hg.2.2.2.2.2.1 ⟨0, 1, hs⟩] at polynomial
  refine ⟨Convolution f g, polynomial, fun x _ => ?_⟩
  exact (lemma_3_8_14 hf hs hM hb (fun y z hy => h y z (lt_min_iff.mp hy).1) hg x).trans
    (by unfold η; exact (mul_div_cancel₀ ε (show 1+4*M ≠ 0 by positivity)).le)

abbrev ApproximateSupportedContinuous := @corollary_3_8_15
abbrev exercise_3_8_7 := @corollary_3_8_15
abbrev VerifyApproximateSupportedContinuous := @exercise_3_8_7

theorem corollary_3_8_18 (hf : ContinuousOn f (Icc 0 1)) (ha : f 0 = 0) (hb : f 1 = 0)
    (hε : 0 < ε) : ∃ P, PolynomialOn (Icc 0 1) P ∧ ∀ x ∈ Icc 0 1, |P x - f x| ≤ ε := by
  obtain ⟨P,hP,h⟩ := corollary_3_8_15 (lemma_3_8_16 hf ha hb)
    (fun x hx => indicator_of_notMem hx f) hε
  exact ⟨P,hP,fun x hx => by simpa [ExtendByZero,remark_3_8_17,hx] using h x hx⟩

abbrev ApproximateVanishingEndpoints := @corollary_3_8_18

theorem corollary_3_8_19 (hf : ContinuousOn f (Icc 0 1)) (hε : 0 < ε) :
    ∃ P, PolynomialOn (Icc 0 1) P ∧ ∀ x ∈ Icc 0 1, |P x - f x| ≤ ε := by
  let F (x : ℝ) := f x - f 0 - x * (f 1 - f 0)
  have hF : ContinuousOn F (Icc 0 1) :=
    (hf.sub continuousOn_const).sub (continuousOn_id.mul continuousOn_const)
  obtain ⟨Q,hQ,h⟩ := corollary_3_8_18 hF (by simp [F]) (by simp [F]) hε
  refine ⟨fun x => Q x + f 0 + x * (f 1 - f 0),polynomialBridge.mpr ?_,fun x hx => ?_⟩
  · obtain ⟨q,hq⟩ := polynomialBridge.mp hQ
    exact ⟨q + C (f 0) + X * C (f 1 - f 0),fun x hx => by simp [hq hx]⟩
  · rw [show Q x + f 0 + x*(f 1 - f 0) - f x = Q x - F x by unfold F; ring]
    exact h x hx

abbrev ApproximateOnUnitInterval := @corollary_3_8_19

theorem theorem_3_8_3 (hf : ContinuousOn f (Icc a b)) (hε : 0 < ε) :
    ∃ P, PolynomialOn (Icc a b) P ∧ ∀ x ∈ Icc a b, |P x - f x| ≤ ε := by
  by_cases h : a < b
  · have hp : 0 < b-a := sub_pos.mpr h
    let S (x : ℝ) := a + (b-a)*x
    let T (y : ℝ) := (y-a)/(b-a)
    have hs : MapsTo S (Icc 0 1) (Icc a b) := by
      intro x hx
      unfold S
      exact ⟨le_add_of_nonneg_right (mul_nonneg hp.le hx.1),
        by linarith [mul_le_of_le_one_right hp.le hx.2]⟩
    have ht : MapsTo T (Icc a b) (Icc 0 1) := fun y hy =>
      ⟨div_nonneg (sub_nonneg.mpr hy.1) hp.le,(div_le_one hp).mpr (by linarith [hy.2])⟩
    have hi (y : ℝ) : S (T y) = y := by
      unfold S T
      field_simp
      ring
    have hc := hf.comp (show ContinuousOn S (Icc 0 1) by unfold S; fun_prop) hs
    obtain ⟨Q,hQ,he⟩ := corollary_3_8_19 hc hε
    refine ⟨Q ∘ T,polynomialBridge.mpr ?_,fun y hy => ?_⟩
    · obtain ⟨q,hq⟩ := polynomialBridge.mp hQ
      refine ⟨q.comp ((X - C a) * C (b-a)⁻¹),fun y hy => ?_⟩
      rw [Function.comp_apply,hq (ht hy)]
      simp [eval_comp,T,div_eq_mul_inv]
    · simpa [hi] using he (T y) (ht hy)
  · refine ⟨fun _ => f a,polynomialBridge.mpr ⟨C (f a),fun x _ => by simp⟩,fun x hx => ?_⟩
    have he : x = a := le_antisymm (hx.2.trans (not_lt.mp h)) hx.1
    simp [he,hε.le]

abbrev WeierstrassApproximation := @theorem_3_8_3

end

end Tao.Analysis2.Chapter03
