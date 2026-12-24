import Zorich.MathematicalAnalysis2.Chapter10.EvaluationNorm
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set MeasureTheory
open scoped ENNReal

-- PDF 70:34–41. Keep the same continuous functions, with the norm
-- obtained by integrating their absolute values over the unit interval.
def unitIntervalInclusion : ScalarCurve ℝ 0 1 →ₗ[ℝ] Lp ℝ 1 (volume : Measure unitInterval) :=
  (ContinuousMap.toLp 1 volume ℝ).toLinearMap

private theorem inclusionAgrees (f : ScalarCurve ℝ 0 1) :
    unitIntervalInclusion f =ᵐ[volume] f :=
  ContinuousMap.coeFn_toLp (𝕜 := ℝ) volume f

-- Almost everywhere equality suffices for continuous functions here.
theorem unitIntervalInclusion_injective : Function.Injective unitIntervalInclusion := by
  intro f g same
  have agree : f =ᵐ[volume] g := by
    have left := inclusionAgrees f
    rw [same] at left
    exact left.symm.trans (inclusionAgrees g)
  let project := projIcc (0 : ℝ) 1 zero_le_one
  have onInterval : (f ∘ project) =ᵐ[volume.restrict unitInterval] (g ∘ project) := by
    apply (ae_restrict_iff_subtype measurableSet_Icc).mpr
    simp only [Function.comp_apply, project, projIcc_val]
    exact agree
  have equal := Measure.eqOn_Icc_of_ae_eq volume zero_ne_one onInterval
    (f.continuous.comp continuous_projIcc).continuousOn
    (g.continuous.comp continuous_projIcc).continuousOn
  ext x
  simpa only [Function.comp_apply, project, projIcc_val] using equal x.property

theorem unitIntervalIntegralNorm (f : ScalarCurve ℝ 0 1) :
    ‖unitIntervalInclusion f‖ = ∫ x : unitInterval, |f x| := by
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [inclusionAgrees f] with x same
  rw [same, Real.norm_eq_abs]

def unitIntervalPower (n : ℕ) : ScalarCurve ℝ 0 1 :=
  ⟨fun x => x.val ^ n, continuous_subtype_val.pow n⟩

private theorem integralOfUnitIntervalPower (n : ℕ) :
    ‖unitIntervalInclusion (unitIntervalPower n)‖ = 1 / (n + 1 : ℝ) := by
  rw [unitIntervalIntegralNorm]
  calc
    _ = ∫ x : unitInterval, x.val ^ n := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => abs_of_nonneg (pow_nonneg x.property.1 n)
    _ = ∫ x in (0 : ℝ)..1, x ^ n := by
      rw [integral_subtype measurableSet_Icc (fun x : ℝ => x ^ n),
        integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]
    _ = _ := by rw [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]

def integralEvaluationNorm : ℝ≥0∞ :=
  letI := NormedAddCommGroup.induced _ _ unitIntervalInclusion unitIntervalInclusion_injective
  letI := NormedSpace.induced ℝ _ _ unitIntervalInclusion
  linearTransformationNorm (evaluationIsLinear (1 : unitInterval)).toLinearMap

-- The endpoint values stay equal to one while the integral norms
-- decrease to zero. The ratios in (10.26) are therefore unbounded.
theorem p070_l34 : integralEvaluationNorm = ∞ := by
  letI := NormedAddCommGroup.induced _ _ unitIntervalInclusion unitIntervalInclusion_injective
  letI := NormedSpace.induced ℝ _ _ unitIntervalInclusion
  let A := (evaluationIsLinear (1 : unitInterval)).toLinearMap
  change linearTransformationNorm A = ∞
  apply top_unique
  rw [(formula_10_26 A).1, ← ENNReal.iSup_natCast]
  apply iSup_le
  intro n
  have value : A (unitIntervalPower n) = 1 := one_pow n
  have nonzero : unitIntervalPower n ≠ 0 := by
    intro zero
    rw [zero, map_zero] at value
    exact zero_ne_one value
  refine le_iSup₂_of_le (unitIntervalPower n) nonzero ?_
  change (n : ℝ≥0∞) ≤ ENNReal.ofReal
    (‖A (unitIntervalPower n)‖ / ‖unitIntervalInclusion (unitIntervalPower n)‖)
  rw [value, norm_one, integralOfUnitIntervalPower, one_div, one_div, inv_inv,
    ← Nat.cast_succ, ENNReal.ofReal_natCast]
  exact Nat.cast_le.mpr (Nat.le_succ n)

abbrev UnboundedEndpointEvaluation := p070_l34

end
end Zorich.MathematicalAnalysis2.Chapter10
