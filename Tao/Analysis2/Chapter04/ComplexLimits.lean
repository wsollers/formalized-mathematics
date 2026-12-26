import Tao.Analysis2.Chapter04.ComplexMetric

/-! Lemma 4.6.14 and Exercise 4.6.10 (PDF 99–101).
Apply Lemma 4.6.13 and the real arithmetic limit laws to each coordinate.
Use the conjugate and squared modulus for a nonzero denominator. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Complex Filter Topology
open scoped ComplexConjugate

variable {u v : ℕ → ℂ} {z w : ℂ}

theorem complexProductLimit (hu : Tendsto u atTop (𝓝 z)) (hv : Tendsto v atTop (𝓝 w)) :
    Tendsto (fun n => u n * v n) atTop (𝓝 (z*w)) := by
  obtain ⟨realU, imagU⟩ := (complexLimitByParts _ _).mp hu
  obtain ⟨realV, imagV⟩ := (complexLimitByParts _ _).mp hv
  rw [complexLimitByParts]
  simp only [mul_re, mul_im]
  exact ⟨(realU.mul realV).sub (imagU.mul imagV), (realU.mul imagV).add (imagU.mul realV)⟩

lemma conjugateSequenceLimit (hu : Tendsto u atTop (𝓝 z)) :
    Tendsto (fun n => conj (u n)) atTop (𝓝 (conj z)) := by
  obtain ⟨realPart, imaginaryPart⟩ := (complexLimitByParts _ _).mp hu
  rw [complexLimitByParts]
  simp only [conj_re, conj_im]
  exact ⟨realPart, imaginaryPart.neg⟩

theorem complexReciprocalLimit (hv : Tendsto v atTop (𝓝 w))
    (hn : ∀ n, v n ≠ 0) (hw : w ≠ 0) :
    Tendsto (fun n => (v n)⁻¹) atTop (𝓝 w⁻¹) := by
  obtain ⟨realPart, imaginaryPart⟩ := (complexLimitByParts _ _).mp hv
  have squares : Tendsto (fun n => ‖v n‖^2) atTop (𝓝 (‖w‖^2)) := by
    simp only [complexSquare]
    exact (realPart.pow 2).add (imaginaryPart.pow 2)
  have scale : Tendsto (fun n => (((‖v n‖^2)⁻¹ : ℝ) : ℂ)) atTop (𝓝 (((‖w‖^2)⁻¹ : ℝ) : ℂ)) := by
    rw [complexLimitByParts]
    simp only [ofReal_re, ofReal_im]
    exact ⟨squares.inv₀ (pow_ne_zero 2 (p099_l17 hw).1.ne'), tendsto_const_nhds⟩
  rw [← complexReciprocalBridge hw]
  exact (complexProductLimit scale (conjugateSequenceLimit hv)).congr
    (fun n => complexReciprocalBridge (hn n))

theorem lemma_4_6_14 (hu : Tendsto u atTop (𝓝 z)) (hv : Tendsto v atTop (𝓝 w)) (c : ℂ) :
    Tendsto (fun n => u n + v n) atTop (𝓝 (z+w)) ∧
    Tendsto (fun n => u n - v n) atTop (𝓝 (z-w)) ∧
    Tendsto (fun n => c * u n) atTop (𝓝 (c*z)) ∧
    Tendsto (fun n => u n * v n) atTop (𝓝 (z*w)) ∧
    Tendsto (fun n => conj (u n)) atTop (𝓝 (conj z)) ∧
    ((∀ n, v n ≠ 0) → w ≠ 0 → Tendsto (fun n => u n / v n) atTop (𝓝 (z/w))) := by
  obtain ⟨realU, imagU⟩ := (complexLimitByParts _ _).mp hu
  obtain ⟨realV, imagV⟩ := (complexLimitByParts _ _).mp hv
  refine ⟨?_, ?_, complexProductLimit tendsto_const_nhds hu, complexProductLimit hu hv,
    conjugateSequenceLimit hu, ?_⟩
  · rw [complexLimitByParts]
    simp only [add_re, add_im]
    exact ⟨realU.add realV, imagU.add imagV⟩
  · rw [complexLimitByParts]
    simp only [sub_re, sub_im]
    exact ⟨realU.sub realV, imagU.sub imagV⟩
  · intro nonzeroTerms nonzeroLimit
    simp only [div_eq_mul_inv]
    exact complexProductLimit hu (complexReciprocalLimit hv nonzeroTerms nonzeroLimit)

abbrev ComplexLimitLaws := @lemma_4_6_14
abbrev exercise_4_6_10 := @lemma_4_6_14
abbrev VerifyComplexLimitLaws := @exercise_4_6_10

end

end Tao.Analysis2.Chapter04
