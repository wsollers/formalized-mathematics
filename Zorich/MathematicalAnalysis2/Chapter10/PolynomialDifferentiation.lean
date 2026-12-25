import Zorich.MathematicalAnalysis2.Chapter10.IntegralEvaluationNorm
import Zorich.MathematicalAnalysis2.Chapter10.LinearContinuityCriterion
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Order.Interval.Set.Infinite

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set MeasureTheory Polynomial
open scoped InnerProductSpace ENNReal

-- PDF 77:38–43. Restrict polynomials to the unit interval, keeping
-- the polynomials themselves as the vectors of the space.
def restrictPolynomial : ℝ[X] →ₗ[ℝ] ScalarCurve ℝ 0 1 where
  toFun P := ⟨fun x => P.eval x.val, P.continuous.comp continuous_subtype_val⟩
  map_add' := by
    intro P Q
    ext x
    exact eval_add
  map_smul' := by
    intro c P
    ext x
    exact eval_smul c P x.val

def polynomialInclusion : ℝ[X] →ₗ[ℝ] Lp ℝ 2 (volume : Measure unitInterval) :=
  (ContinuousMap.toLp 2 volume ℝ).toLinearMap.comp restrictPolynomial

private theorem inclusionAgreesOnInterval (P : ℝ[X]) :
    polynomialInclusion P =ᵐ[volume] fun x : unitInterval => P.eval x.val :=
  ContinuousMap.coeFn_toLp (𝕜 := ℝ) volume (restrictPolynomial P)

-- Equality almost everywhere gives equality on the closed interval
-- by continuity, hence equality of polynomials at infinitely many points.
theorem polynomialInclusion_injective : Function.Injective polynomialInclusion := by
  intro P Q same
  have agree : (fun x => P.eval x) =ᵐ[volume.restrict unitInterval] (fun x => Q.eval x) := by
    apply (ae_restrict_iff_subtype measurableSet_Icc).mpr
    have left := inclusionAgreesOnInterval P
    rw [same] at left
    exact left.symm.trans (inclusionAgreesOnInterval Q)
  have equal := Measure.eqOn_Icc_of_ae_eq volume zero_ne_one agree
    P.continuous.continuousOn Q.continuous.continuousOn
  exact P.eq_of_infinite_eval_eq Q ((Icc_infinite zero_lt_one).mono fun _ h => equal h)

abbrev polynomialNormedGroup : NormedAddCommGroup ℝ[X] :=
  NormedAddCommGroup.induced _ _ polynomialInclusion polynomialInclusion_injective

abbrev polynomialNormedSpace :
    @NormedSpace ℝ ℝ[X] _ polynomialNormedGroup.toSeminormedAddCommGroup :=
  NormedSpace.induced ℝ _ _ polynomialInclusion

section IntegralNorm
attribute [local instance] polynomialNormedGroup polynomialNormedSpace

theorem polynomialNormSquared (P : ℝ[X]) :
    ‖P‖ ^ 2 = ∫ x in (0 : ℝ)..1, P.eval x ^ 2 := by
  change ‖polynomialInclusion P‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc, ← integral_subtype measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards [inclusionAgreesOnInterval P] with x agree
  rw [agree, RCLike.inner_apply, RCLike.conj_to_real, sq]

theorem p077_l38 (P : ℝ[X]) :
    ‖P‖ = Real.sqrt (∫ x in (0 : ℝ)..1, P.eval x ^ 2) := by
  rw [← polynomialNormSquared, Real.sqrt_sq (norm_nonneg _)]

-- The squares of the lengths of 1, X, X², ... decrease as 1/(2n+1).
theorem monomialNormSquared (n : ℕ) :
    ‖(X : ℝ[X]) ^ n‖ ^ 2 = 1 / (2 * (n : ℝ) + 1) := by
  rw [polynomialNormSquared]
  simp_rw [eval_pow, eval_X, ← pow_mul]
  rw [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
  push_cast
  rw [mul_comm (n : ℝ)]

-- PDF 77:44–46. Differentiation takes X^(n+1) to (n+1) X^n,
-- so each of the ratios in (10.26) at these inputs is at least n+1.
theorem exercise_10_2_5_a : ¬ Continuous (derivative : ℝ[X] →ₗ[ℝ] ℝ[X]) := by
  intro continuous
  let D : ℝ[X] →ₗ[ℝ] ℝ[X] := derivative
  have finite := (finiteLinearNorm_iff_continuous D).mpr continuous
  obtain ⟨n, large⟩ := exists_nat_gt (linearTransformationNorm D).toReal
  have decreasing : ‖(X : ℝ[X]) ^ (n + 1)‖ ≤ ‖(X : ℝ[X]) ^ n‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [monomialNormSquared, monomialNormSquared, Nat.cast_add, Nat.cast_one]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have positive : 0 < ‖(X : ℝ[X]) ^ (n + 1)‖ :=
    norm_pos_iff.mpr (pow_ne_zero _ X_ne_zero)
  have bound := formula_10_27 ((p066_l23 ℝ _ _).symm D) finite
    (fun _ => X ^ (n + 1))
  rw [Fin.prod_univ_one] at bound
  change ‖derivative ((X : ℝ[X]) ^ (n + 1))‖ ≤
    (linearTransformationNorm D).toReal * ‖(X : ℝ[X]) ^ (n + 1)‖ at bound
  rw [derivative_X_pow_succ, ← smul_eq_C_mul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity)] at bound
  have tooLarge := mul_lt_mul_of_pos_right (lt_add_of_lt_of_nonneg large zero_le_one) positive
  exact tooLarge.not_ge ((mul_le_mul_of_nonneg_left decreasing (by positivity)).trans bound)

abbrev PolynomialIntegralNorm := p077_l38
abbrev DiscontinuousPolynomialDerivative := exercise_10_2_5_a

end IntegralNorm
end
end Zorich.MathematicalAnalysis2.Chapter10
