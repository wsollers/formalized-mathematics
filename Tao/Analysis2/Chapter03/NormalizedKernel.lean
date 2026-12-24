import Tao.Analysis2.Chapter03.PolynomialKernels

/-! Lemma 3.8.8. A sufficiently high normalized polynomial concentrates at zero (PDF 73, 78). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Set Filter Topology Polynomial Tao.Analysis1.Chapter11

theorem lemma_3_8_8 {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ f, ApproximateIdentity ε δ f ∧ PolynomialOn (Icc (-1) 1) f := by
  have h₀ : 0 ≤ 1 - δ^2 := by nlinarith
  have h₁ : 1 - δ^2 < 1 := by nlinarith
  have ht := tendsto_self_mul_const_pow_of_lt_one h₀ h₁
  obtain ⟨n,hn,hsmall⟩ := ((eventually_gt_atTop (0 : ℕ)).and (ht.eventually (gt_mem_nhds hε))).exists
  change (n : ℝ) * (1 - δ^2)^n < ε at hsmall
  obtain ⟨A,hA,hB⟩ := kernelAreaForNormalization n hn
  have hA' : 0 < A := lt_of_lt_of_le (by positivity) hB
  have hN : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hS : Real.sqrt n ≤ n := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg n),Real.sqrt_nonneg (n : ℝ)]
  have hc : 1/A ≤ n := by
    have hp : 0 < Real.sqrt n := by positivity
    have h := one_div_le_one_div_of_le (by positivity) hB
    rw [one_div_one_div] at h
    exact h.trans hS
  let p (x : ℝ) := 1/A * kernelPower n x
  let f := ExtendByZero (-1) 1 p
  have hf : Continuous f := continuousExtensionByZero (by norm_num)
    (by unfold p kernelPower; fun_prop) (by simp [p,kernelPower,hn.ne'])
    (by simp [p,kernelPower,hn.ne'])
  have hsup : SupportedOn (-1) 1 f := fun x hx => indicator_of_notMem hx p
  have he : EqOn f p (Icc (-1) 1) := fun x hx => indicator_of_mem hx p
  have hplus (x : ℝ) (hx : x ∈ Icc (-1) 1) : 0 ≤ f x := by
    rw [he hx]
    exact mul_nonneg (by positivity) (kernelNonneg n x hx)
  refine ⟨f,⟨hε,hδ,hδ',hsup,hplus,hf,(compactIntegralOn hf hsup).mpr ?_,?_⟩,?_⟩
  · have h := hA.scale (1/A)
    rw [show 1/A*A = 1 by field_simp] at h
    exact h.congr he.symm
  · intro x hx hx'
    have hm := abs_le.mp hx'
    rw [abs_of_nonneg (hplus x hm),he hm]
    apply le_trans _ hsmall.le
    have hsq : δ^2 ≤ x^2 := by nlinarith [sq_abs x]
    exact mul_le_mul hc (pow_le_pow_left₀ (by nlinarith [hm.1,hm.2]) (sub_le_sub_left hsq 1) n)
      (kernelNonneg n x hm) (by positivity)
  · apply polynomialBridge.mpr
    refine ⟨C (1/A)*(1-X^2)^n,fun x hx => ?_⟩
    rw [he hx]
    simp [p,kernelPower]

abbrev PolynomialApproximationToIdentity := @lemma_3_8_8
abbrev exercise_3_8_2_c := @lemma_3_8_8
abbrev VerifyPolynomialApproximationToIdentity := @exercise_3_8_2_c

end

end Tao.Analysis2.Chapter03
