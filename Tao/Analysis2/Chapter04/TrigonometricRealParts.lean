import Tao.Analysis2.Chapter04.TrigonometricSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Trigonometric

/-! PDF 103. The complex trigonometric functions restrict to real
functions on the real line. Extract the real and imaginary parts of
the imaginary exponential as in Theorem 4.7.2(f). -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Complex
open scoped ComplexConjugate

theorem complexCosBridge (z : ℂ) : complexCos z = Complex.cos z := by
  rw [complexCos,definition_4_7_1_cos,complexExpBridge,Complex.cos,mul_comm I z,neg_mul]

theorem complexSinBridge (z : ℂ) : complexSin z = Complex.sin z := by
  rw [complexSin,definition_4_7_1_sin,complexExpBridge,Complex.sin,mul_comm I z,neg_mul,
    div_eq_div_iff (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) I_ne_zero) (by norm_num)]
  rw [mul_mul_mul_comm _ I _ I,I_mul_I]
  ring

theorem imaginaryExponentialConjugate (x : ℝ) :
    conj (complexExp (I*x)) = complexExp (-(I*x)) := by
  rw [← p100_l72,map_mul,conj_I,conj_ofReal,neg_mul]

theorem p103_l03 (x : ℝ) :
    complexCos x = ((complexExp (I*x)).re:ℂ) ∧
    complexSin x = ((complexExp (I*x)).im:ℂ) := by
  rw [complexCos,complexSin,definition_4_7_1_cos,definition_4_7_1_sin,
    ← imaginaryExponentialConjugate]
  exact ⟨(exercise_4_6_5 _).1.symm,(exercise_4_6_5 _).2.symm⟩

abbrev RealTrigonometricValues := p103_l03

theorem theorem_4_7_2_f_parts (x : ℝ) :
    Real.cos x = (complexExp (I*x)).re ∧ Real.sin x = (complexExp (I*x)).im := by
  obtain ⟨hc,hs⟩ := p103_l03 x
  rw [complexCosBridge,← ofReal_cos] at hc
  rw [complexSinBridge,← ofReal_sin] at hs
  exact ⟨ofReal_injective hc,ofReal_injective hs⟩

abbrev TrigonometricParts := theorem_4_7_2_f_parts

theorem theorem_4_7_2_f (x : ℝ) :
    complexExp (I*x) = (Real.cos x:ℂ) + I*Real.sin x ∧
    complexExp (-(I*x)) = (Real.cos x:ℂ) - I*Real.sin x := by
  rw [← imaginaryExponentialConjugate,(theorem_4_7_2_f_parts x).1,(theorem_4_7_2_f_parts x).2]
  exact ⟨(p098_l21 _).2.2,definition_4_6_8_conj _⟩

abbrev ImaginaryExponentialFormula := theorem_4_7_2_f

theorem p103_l15 (z : ℂ) : AnalyticAt ℂ complexCos z ∧ AnalyticAt ℂ complexSin z := by
  have h : AnalyticAt ℂ (fun x : ℂ => I*x) z := analyticAt_const.mul analyticAt_id
  have hp : AnalyticAt ℂ (fun x : ℂ => complexExp (I*x)) z := by rw [complexExpBridge]; exact h.cexp
  have hn : AnalyticAt ℂ (fun x : ℂ => complexExp (-(I*x))) z := by
    rw [complexExpBridge]
    exact h.neg.cexp
  exact ⟨(hp.add hn).div analyticAt_const (by norm_num),
    (hp.sub hn).div analyticAt_const (mul_ne_zero (by norm_num) I_ne_zero)⟩

abbrev ComplexTrigonometricAnalytic := p103_l15

end

end Tao.Analysis2.Chapter04
