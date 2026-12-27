import Zorich.MathematicalAnalysis2.Chapter10.UniformPartialChange

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Filter Asymptotics Topology

variable {a b : ℝ} {L : LagrangianPoint → ℝ}

-- PDF 107:50–64. Apply (10.77) at the three arguments of L.
-- Even though the maximizing parameter and index may vary
-- with x, all the partial changes are bounded by ε/3.
theorem integrandRemainder (smooth : definition_10_4_1 ℝ univ L)
    (f : differentiableCurves a b) :
    (fun h => formula_10_73 smooth (f + h) - formula_10_73 smooth f -
      (integrandDifferential smooth f).val h) =o[𝓝 0] (fun h => h) := by
  apply IsLittleO.of_bound
  intro ε positive
  filter_upwards [uniformPartialChange smooth f (show 0 < ε / 3 by positivity)] with h close
  apply (ContinuousMap.norm_le _ (mul_nonneg positive.le (norm_nonneg h))).mpr
  intro x
  let u := trajectory f x.val
  let Δ := trajectoryVariation h x
  obtain ⟨first, θ, inside, i, _, last⟩ := formula_10_77_corrected smooth u Δ
  have small : 3 * partialChange L u Δ θ i ≤ ε := by
    have coordinate : partialChange L u Δ θ i < ε / 3 := close x θ inside i
    linarith
  have bound : 3 * partialChange L u Δ θ i * ‖Δ.ofLp‖ ≤ ε * ‖h‖ :=
    mul_le_mul small (trajectoryVariation_bound h x) (norm_nonneg _) positive.le
  change ‖L (trajectory (f + h) x.val) - L u - (integrandDifferential smooth f).val h x‖ ≤ _
  rw [Real.norm_eq_abs, trajectory_add, integrandDifferential_sum]
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg positive.le (norm_nonneg h))).mp
  exact (first.trans last).trans (ENNReal.ofReal_le_ofReal bound)

-- PDF 107:23–29 and 108:3. The same three inputs enter both
-- partials. The coefficient of the first partial vanishes
-- because the independent variable does not change.
theorem formula_10_76_corrected (smooth : definition_10_4_1 ℝ univ L)
    (f : differentiableCurves a b) :
    ∃ d : definition_10_3_1 univ (formula_10_73 smooth) f ℝ,
      differentialAt d = integrandDifferential smooth f ∧
      ∀ (h : differentiableCurves a b) (x : Icc a b),
        (differentialAt d).val h x =
          lagrangianPartial L (trajectory f x.val) 1 * h.val.1 x +
          lagrangianPartial L (trajectory f x.val) 2 * h.val.2 x := by
  have expansion : formula_10_31 univ (formula_10_73 smooth) f (integrandDifferential smooth f)
      (fun h => formula_10_73 smooth (f + h) - formula_10_73 smooth f -
        (integrandDifferential smooth f).val h) :=
    ⟨fun h _ => (add_sub_cancel _ _).symm,
      (integrandRemainder smooth f).mono nhdsWithin_le_nhds⟩
  obtain ⟨d, derivative⟩ := differentialOfExpansion (by simp) expansion
  refine ⟨d, derivative, fun h x => ?_⟩
  exact congrArg (fun A : continuousLinearSubspace ℝ (differentiableCurves a b)
    (ScalarCurve ℝ a b) => A.val h x) derivative

abbrev DifferentiableVariationalIntegrand := @formula_10_76_corrected

end
end Zorich.MathematicalAnalysis2.Chapter10
