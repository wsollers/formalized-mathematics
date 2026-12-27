import Zorich.MathematicalAnalysis2.Chapter10.DifferentialChainRule
import Zorich.MathematicalAnalysis2.Chapter10.IntegralFactor
import Zorich.MathematicalAnalysis2.Chapter10.IntegrandDerivative

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set

-- PDF 108:4–11. Factor the functional into the integrand map
-- and integration. The chain rule integrates the entire sum
-- in (10.76), with h′ multiplying only the third partial.
theorem formula_10_78_corrected {a b : ℝ} {L : LagrangianPoint → ℝ}
    (ordered : a ≤ b) (smooth : definition_10_4_1 ℝ univ L) (f : differentiableCurves a b) :
    ∃ d : definition_10_3_1 univ (formula_10_71 a b L) f ℝ,
      ∀ h : differentiableCurves a b, (differentialAt d).val h =
        ∫ x in a..b, lagrangianPartial L (trajectory f x) 1 * curveIntegrand h.val.1 x +
          lagrangianPartial L (trajectory f x) 2 * curveIntegrand h.val.2 x := by
  rw [p107_l07 ordered smooth]
  obtain ⟨first, _, evaluate⟩ := formula_10_76_corrected smooth f
  obtain ⟨second, _, integrate⟩ := (p107_l21 ordered).2.2 (formula_10_73 smooth f)
  obtain ⟨d, derivative⟩ := p080_l10 isOpen_univ isOpen_univ
    (fun _ _ => mem_univ _) (mem_univ f) first second
  refine ⟨d, fun h => ?_⟩
  rw [derivative]
  change (differentialAt second).val ((differentialAt first).val h) = _
  rw [integrate]
  apply intervalIntegral.integral_congr
  intro x member
  rw [uIcc_of_le ordered] at member
  simp only [curveIntegrandAt _ member]
  exact evaluate h ⟨x, member⟩

abbrev DifferentialOfVariationalFunctional := @formula_10_78_corrected

end
end Zorich.MathematicalAnalysis2.Chapter10
