import Zorich.MathematicalAnalysis2.Chapter10.DifferentiableCurves
import Zorich.MathematicalAnalysis2.Chapter10.ContinuousDifferentiability
import Zorich.MathematicalAnalysis2.Chapter10.DifferentialContinuity
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set MeasureTheory

abbrev LagrangianPoint := EuclideanSpace ℝ (Fin 3)

variable {a b : ℝ} {L : LagrangianPoint → ℝ}

-- PDF 106:18–31. The three inputs of L are x, f(x) and f′(x).
-- Use the same extensions by zero as for the integral functional
-- of §10.2. Only the values on the closed segment matter.
def trajectory (f : differentiableCurves a b) (x : ℝ) : LagrangianPoint :=
  WithLp.toLp 2 ![x, curveIntegrand f.val.1 x, curveIntegrand f.val.2 x]

def formula_10_71 (a b : ℝ) (L : LagrangianPoint → ℝ) : differentiableCurves a b → ℝ :=
  fun f => ∫ x in a..b, L (trajectory f x)

theorem trajectoryContinuous (f : differentiableCurves a b) :
    ContinuousOn (trajectory f) (Icc a b) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn
  apply continuousOn_pi.mpr
  intro i
  fin_cases i
  · exact continuousOn_id
  · exact curveIntegrandContinuous _
  exact curveIntegrandContinuous _

theorem lagrangianContinuous (smooth : definition_10_4_1 ℝ univ L) : Continuous L := by
  obtain ⟨d, _⟩ := smooth
  exact continuous_iff_continuousAt.mpr fun z => p079_l24 (d.2 z (mem_univ _))

-- The integral exists by continuity of the integrand. This
-- calculation also covers a singleton segment, giving value zero.
theorem formula_10_72 (ordered : a ≤ b) (smooth : definition_10_4_1 ℝ univ L)
    (f : differentiableCurves a b) :
    IntervalIntegrable (fun x => L (trajectory f x)) volume a b ∧
      formula_10_71 a b L f =
        ∫ x in a..b, L (WithLp.toLp 2 ![x, curveIntegrand f.val.1 x,
          curveIntegrand f.val.2 x]) := by
  refine ⟨ContinuousOn.intervalIntegrable ?_, rfl⟩
  rw [uIcc_of_le ordered]
  exact (lagrangianContinuous smooth).comp_continuousOn (trajectoryContinuous f)

-- PDF 106:32–33. Any pair of representatives for f and f′
-- gives this same real number.
theorem variationalIntegral_congr (ordered : a ≤ b) (f : differentiableCurves a b)
    (g v : ℝ → ℝ) (position : ∀ t : Icc a b, g t = f.val.1 t)
    (velocity : ∀ t : Icc a b, v t = f.val.2 t) :
    formula_10_71 a b L f = ∫ x in a..b, L (WithLp.toLp 2 ![x, g x, v x]) := by
  apply intervalIntegral.integral_congr
  intro x member
  rw [uIcc_of_le ordered] at member
  change L (trajectory f x) = L (WithLp.toLp 2 ![x, g x, v x])
  rw [trajectory, curveIntegrandAt _ member, curveIntegrandAt _ member,
    ← position ⟨x, member⟩, ← velocity ⟨x, member⟩]

abbrev VariationalFunctional := formula_10_71
abbrev VariationalIntegral := @formula_10_72

end
end Zorich.MathematicalAnalysis2.Chapter10
