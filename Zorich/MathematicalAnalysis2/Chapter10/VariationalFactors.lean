import Zorich.MathematicalAnalysis2.Chapter10.VariationalFunctional
import Zorich.MathematicalAnalysis2.Chapter10.LinearDifferential

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set MeasureTheory

variable {a b : ℝ} {L : LagrangianPoint → ℝ}

-- PDF 107:7–14. The first mapping returns the continuous
-- integrand, with its independent variable restricted to [a,b].
def formula_10_73 (smooth : definition_10_4_1 ℝ univ L)
    (f : differentiableCurves a b) : ScalarCurve ℝ a b :=
  ⟨(Icc a b).restrict (L ∘ trajectory f),
    continuousOn_iff_continuous_restrict.mp
      ((lagrangianContinuous smooth).comp_continuousOn (trajectoryContinuous f))⟩

-- The missing separator in (10.74) is restored from (10.72).
theorem formula_10_74_corrected (smooth : definition_10_4_1 ℝ univ L)
    (f : differentiableCurves a b) (x : Icc a b) :
    formula_10_73 smooth f x = L (WithLp.toLp 2 ![x.val, f.val.1 x, f.val.2 x]) := by
  change L (trajectory f x.val) = _
  rw [trajectory, curveIntegrandAt _ x.property, curveIntegrandAt _ x.property]

-- PDF 107:15–20. The second mapping is the integral functional
-- of §10.2, Example 3.
def formula_10_75 (a b : ℝ) (g : ScalarCurve ℝ a b) : ℝ :=
  ∫ x in a..b, curveIntegrand g x

theorem p107_l07 (ordered : a ≤ b) (smooth : definition_10_4_1 ℝ univ L) :
    formula_10_71 a b L = formula_10_75 a b ∘ formula_10_73 smooth := by
  funext f
  apply intervalIntegral.integral_congr
  intro x member
  rw [uIcc_of_le ordered] at member
  exact (curveIntegrandAt (formula_10_73 smooth f) member).symm

-- A literal product f(x)f′(x) cannot replace those two arguments.
-- Take the smooth Lagrangian returning its second input.
private def positionProjection : continuousLinearSubspace ℝ LagrangianPoint ℝ :=
  ⟨{ toFun := fun z => z 1
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl }, PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1⟩

private theorem positionSmooth : definition_10_4_1 ℝ univ positionProjection.val := by
  letI := p093_l09 ℝ LagrangianPoint ℝ
  let d : differentiableOnOpenSet ℝ univ positionProjection.val :=
    ⟨isOpen_univ, fun z _ => (example_10_3_2 positionProjection z).choose⟩
  have constant : formula_10_51 d = fun _ => positionProjection := by
    funext z
    obtain ⟨existsDerivative, value⟩ := example_10_3_2 positionProjection z.val
    exact ((proposition_10_3_1 existsDerivative).unique (derivativeMapping_at d z)
      (differentialAt_spec existsDerivative)).trans value
  exact ⟨d, by rw [constant]; exact continuous_const⟩

private def constantPath (c : ℝ) : differentiableCurves 0 1 := by
  refine ⟨(ContinuousMap.const _ c, 0), fun x => ?_⟩
  exact (hasDerivWithinAt_const x.val (Icc (0 : ℝ) 1) c).congr_of_mem
    (fun t member => curveIntegrandAt _ member) x.property

-- Both constant paths give zero products, but the integrands
-- have different values even at the same point of the segment.
theorem formula_10_74_obstruction :
    ∃ (L : LagrangianPoint → ℝ) (smooth : definition_10_4_1 ℝ univ L),
      ¬ ∃ G : ℝ → ℝ → ℝ, ∀ (f : differentiableCurves 0 1) (x : Icc (0 : ℝ) 1),
        formula_10_73 smooth f x = G x (f.val.1 x * f.val.2 x) := by
  refine ⟨positionProjection.val, positionSmooth, ?_⟩
  rintro ⟨G, factors⟩
  let x : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have test (c : ℝ) : c = G 0 0 := by
    have value := factors (constantPath c) x
    rw [formula_10_74_corrected] at value
    change c = G 0 (c * 0) at value
    rwa [mul_zero] at value
  exact zero_ne_one ((test 0).trans (test 1).symm)

abbrev VariationalIntegrand := @formula_10_73
abbrev VariationalIntegrandValue := @formula_10_74_corrected
abbrev IntegralOfIntegrand := formula_10_75
abbrev VariationalFunctionalComposition := @p107_l07
abbrev ProductLosesPosition := formula_10_74_obstruction

end
end Zorich.MathematicalAnalysis2.Chapter10
