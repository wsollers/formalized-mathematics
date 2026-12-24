import Tao.Analysis2.Chapter03.KernelArea

/-! Definition 3.8.6 and Lemma 3.8.8. Normalize the polynomial from
Exercise 3.8.2 and extend by zero (PDF 73 and 78). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Set Filter Topology Polynomial

def definition_3_8_6 (ε δ : ℝ) (g : ℝ → ℝ) : Prop :=
  0 < ε ∧ 0 < δ ∧ δ < 1 ∧ SupportedOn (-1) 1 g ∧
  (∀ x ∈ Icc (-1) 1, 0 ≤ g x) ∧ Continuous g ∧ CompactArea g 1 ∧
  ∀ x, δ ≤ |x| → |x| ≤ 1 → |g x| ≤ ε

abbrev ApproximationToIdentity := definition_3_8_6

lemma StepArea.scale {f : ℝ → ℝ} {a b s : ℝ} (step : StepArea f a b s) (c : ℝ) :
    StepArea (fun x => c * f x) a b (c*s) := by
  induction step with
  | constant ordered value =>
    rw [← mul_assoc]
    exact .constant ordered fun x hx => congrArg (c * ·) (value x hx)
  | join _ _ left right =>
    rw [mul_add]
    exact left.join right

lemma RiemannArea.positiveScaleValue {a b A B c : ℝ} {f g : ℝ → ℝ}
    (original : RiemannArea f a b A) (scaled : RiemannArea g a b B)
    (positive : 0 < c) (agree : EqOn g (fun x => c * f x) (Icc a b)) :
    B = c * A := by
  rw [mul_comm]
  apply le_antisymm
  · apply (div_le_iff₀ positive).mp
    apply original.upper.2
    rintro t ⟨h, step, above⟩
    apply (div_le_iff₀ positive).mpr
    rw [mul_comm]
    apply scaled.upper.1
    exact ⟨_, step.scale c, fun x hx =>
      (agree hx).trans_le (mul_le_mul_of_nonneg_left (above x hx) positive.le)⟩
  · apply (le_div_iff₀ positive).mp
    apply original.lower.2
    rintro s ⟨h, step, below⟩
    apply (le_div_iff₀ positive).mpr
    rw [mul_comm]
    apply scaled.lower.1
    exact ⟨_, step.scale c, fun x hx =>
      (mul_le_mul_of_nonneg_left (below x hx) positive.le).trans_eq (agree hx).symm⟩

lemma chooseKernelExponent {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) * (1 - δ^2)^n < ε := by
  have h₀ : 0 ≤ 1 - δ^2 := by nlinarith
  have h₁ : 1 - δ^2 < 1 := by nlinarith
  have decay := tendsto_self_mul_const_pow_of_lt_one h₀ h₁
  exact ((eventually_gt_atTop (0 : ℕ)).and (decay.eventually (gt_mem_nhds hε))).exists

lemma scaledKernelProperties {ε δ A : ℝ} {n : ℕ} (hn : 0 < n) (hδ : 0 < δ)
    (hsmall : (n : ℝ) * (1 - δ^2)^n < ε) (hB : 1 / Real.sqrt n ≤ A) :
    ∃ f, SupportedOn (-1) 1 f ∧ (∀ x ∈ Icc (-1) 1, 0 ≤ f x) ∧ Continuous f ∧
      EqOn f (fun x => 1/A * kernelPower n x) (Icc (-1) 1) ∧
      (∀ x, δ ≤ |x| → |x| ≤ 1 → |f x| ≤ ε) ∧ PolynomialOn (Icc (-1) 1) f := by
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
  refine ⟨f, hsup, hplus, hf, he, ?_, ?_⟩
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

theorem lemma_3_8_8 {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ f, ApproximationToIdentity ε δ f ∧ PolynomialOn (Icc (-1) 1) f := by
  obtain ⟨n, hn, small⟩ := chooseKernelExponent hε hδ hδ'
  obtain ⟨A, area, bound⟩ := exercise_3_8_2_b n hn
  have positive : 0 < A := lt_of_lt_of_le (by positivity) bound
  obtain ⟨f, support, nonneg, continuous, agree, tail, polynomial⟩ :=
    scaledKernelProperties hn hδ small bound
  refine ⟨f, ⟨hε, hδ, hδ', support, nonneg, continuous, ?_, tail⟩, polynomial⟩
  obtain ⟨B, scaled⟩ := continuousIntervalArea (continuous.continuousOn (s := Icc (-1) 1))
  refine (compactAreaOn continuous support).mpr ?_
  rw [ClosedIntervalArea, if_pos area.ordered] at scaled ⊢
  have unit : B = 1 := (area.positiveScaleValue scaled (by positivity : 0 < 1/A) agree).trans
    (one_div_mul_cancel positive.ne')
  exact unit ▸ scaled

abbrev PolynomialApproximationToIdentity := @lemma_3_8_8
abbrev exercise_3_8_2_c := @lemma_3_8_8
abbrev VerifyPolynomialApproximationToIdentity := @exercise_3_8_2_c

end

end Tao.Analysis2.Chapter03
