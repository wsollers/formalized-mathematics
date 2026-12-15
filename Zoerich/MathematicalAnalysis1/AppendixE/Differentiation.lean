import Zoerich.MathematicalAnalysis1.AppendixE.Functionals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

namespace Zoerich.MathematicalAnalysis1.AppendixE
noncomputable section
open ExaminationTopics MeasureTheory Set Filter Topology
open scoped ContDiff

abbrev testD : Tests →L[ℝ] Tests := TestFunction.lineDerivCLM ℝ (1 : ℝ)
abbrev distD : topic_2_1_9_distribution →L[ℝ] topic_2_1_9_distribution :=
  Distribution.lineDerivCLM (1 : ℝ)

lemma oneSmooth (φ : Tests) : ContDiff ℝ 1 φ := φ.contDiff.of_le (by simp)

theorem p604_l44 (φ : Tests) : ⇑(testD φ) = deriv φ := by
  funext x
  rw [testD,TestFunction.lineDerivCLM_apply_of_le (by simp),
    (((oneSmooth φ).differentiable one_ne_zero) x).lineDeriv_eq_fderiv] <;> rfl
abbrev SmoothTestDerivative := p604_l44

def equation_e_9 (A : p603_l33) : p603_l33 := -(A.comp testD.toLinearMap)
abbrev NegativeTransposeDerivative := equation_e_9

theorem p604_l47 (A : topic_2_1_9_distribution) :
    asForm (distD A) = equation_e_9 (asForm A) := by
  apply LinearMap.ext
  intro φ
  change distD A φ = -A (testD φ)
  exact Distribution.lineDerivCLM_apply
abbrev DerivativePreservesDistributions := p604_l47

abbrev p604_l48 : p603_l33 →ₗ[ℝ] Tests →ₗ[ℝ] ℝ := LinearMap.id
abbrev BilinearTestPairing := p604_l48

theorem equation_e_10 (A : p603_l33) (φ : Tests) :
    p604_l48 (equation_e_9 A) φ = -p604_l48 A (testD φ) := rfl
abbrev DualityDerivativeRule := equation_e_10

theorem equation_e_8 {f : ℝ → ℝ} (h : ContDiff ℝ 1 f) (s : HasCompactSupport f)
    (φ : Tests) : p603_l17 (deriv f) φ = -p603_l17 f (testD φ) := by
  rw [p603_l20 (h.continuous_deriv le_rfl).locallyIntegrable,
    p603_l20 h.continuous.locallyIntegrable,p604_l44]
  have v := oneSmooth φ
  have B := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := f) (v := ⇑φ) (u' := deriv f) (v' := deriv φ)
    (fun x _ => (h.differentiable one_ne_zero x).hasDerivAt)
    (fun x _ => (v.differentiable one_ne_zero x).hasDerivAt)
    ((h.continuous.mul (v.continuous_deriv le_rfl)).integrable_of_hasCompactSupport s.mul_right)
    (((h.continuous_deriv le_rfl).mul v.continuous).integrable_of_hasCompactSupport s.deriv.mul_right)
    ((h.continuous.mul v.continuous).integrable_of_hasCompactSupport s.mul_right)
  rw [B,neg_neg]
abbrev CompactIntegrationByParts := @equation_e_8

theorem p604_l07 {f : ℝ → ℝ} (h : ContDiff ℝ 1 f) (s : HasCompactSupport f) :
    distD (p603_l17 f) = p603_l17 (deriv f) := by
  apply UniformConvergenceCLM.ext
  intro φ
  exact (equation_e_8 h s φ).symm
abbrev RegularDerivativeCompatibility := @p604_l07

theorem p604_l24_obstruction :
    ∃ (f : ℝ → ℝ) (φ : Tests), ContDiff ℝ 1 f ∧ HasCompactSupport f ∧
      p603_l17 (deriv f) φ ≠ p603_l17 f (testD φ) := by
  obtain ⟨φ,u⟩ := unitTest
  have n : ∃ x, testD φ x ≠ 0 := by
    by_contra! h
    have B := HasCompactSupport.integral_Ioi_deriv_eq (oneSmooth φ) φ.hasCompactSupport 0
    rw [← p604_l44,u] at B
    simp [h] at B
  obtain ⟨x,hx⟩ := n
  let f := testD φ
  have p : 0 < p603_l17 f f := by
    rw [p603_l20 f.continuous.locallyIntegrable]
    exact (f.continuous.mul f.continuous).integral_pos_of_hasCompactSupport_nonneg_nonzero
      f.hasCompactSupport.mul_right (fun t => mul_self_nonneg _) (x := x) (mul_ne_zero hx hx)
  refine ⟨f,φ,oneSmooth f,f.hasCompactSupport,?_⟩
  rw [equation_e_8 (oneSmooth f) f.hasCompactSupport]
  exact ne_of_lt ((neg_neg_of_pos p).trans p)
abbrev PositiveSquareRefutesUnsignedRule := p604_l24_obstruction

theorem p605_l25 (A : p603_l33) (n : ℕ) (φ : Tests) :
    (equation_e_9^[n] A) φ = (-1 : ℝ)^n * A (testD^[n] φ) ∧
    ⇑(testD^[n] φ) = iteratedDeriv n φ := by
  induction n generalizing φ with
  | zero => simp
  | succ n ih =>
    constructor
    · rw [Function.iterate_succ_apply',show equation_e_9 (equation_e_9^[n] A) φ =
          -(equation_e_9^[n] A) (testD φ) from rfl,
        (ih (testD φ)).1,Function.iterate_succ_apply,pow_succ]
      ring
    · rw [Function.iterate_succ_apply',p604_l44,(ih φ).2,iteratedDeriv_succ]
abbrev AllOrdersOnGeneralizedFunctions := p605_l25

end
end Zoerich.MathematicalAnalysis1.AppendixE
