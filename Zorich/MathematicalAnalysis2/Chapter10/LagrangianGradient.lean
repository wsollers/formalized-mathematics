import Zorich.MathematicalAnalysis2.Chapter10.VariationalFactors
import Zorich.MathematicalAnalysis2.Chapter10.NumericalPartialDerivatives
import Zorich.MathematicalAnalysis2.Chapter10.LinearRemainderBound

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set
open scoped ENNReal RealInnerProductSpace

-- PDF 107:30–49. The coordinates of the gradient are the
-- ordinary numerical partial derivatives in the order (x,f,f′).
def lagrangianPartial (L : LagrangianPoint → ℝ) (u : LagrangianPoint) (i : Fin 3) : ℝ :=
  deriv (definition_10_3_3 L u i) (u i)

def lagrangianGradient (L : LagrangianPoint → ℝ) (u : LagrangianPoint) : LagrangianPoint :=
  WithLp.toLp 2 (lagrangianPartial L u)

variable {L : LagrangianPoint → ℝ}

theorem lagrangianPartial_continuous (smooth : definition_10_4_1 ℝ univ L) (i : Fin 3) :
    Continuous (fun u => lagrangianPartial L u i) := by
  obtain ⟨d, derivative⟩ := smooth
  have partials := (p094_l23 d).mp ⟨L, rfl, d, derivative⟩ i
  rw [← continuousOn_univ, continuousOn_iff_continuous_restrict]
  exact partials

theorem lagrangianGradient_continuous (smooth : definition_10_4_1 ℝ univ L) :
    Continuous (lagrangianGradient L) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    (continuous_pi fun i => lagrangianPartial_continuous smooth i)

-- Rewrite the sum of partial differentials (10.45) using their
-- values on 1, the coefficients in (10.77).
theorem lagrangianDerivative_apply (d : differentiableOnOpenSet ℝ univ L)
    (u h : LagrangianPoint) :
    (differentialAt (d.2 u (mem_univ _))).val h =
      ∑ i, lagrangianPartial L u i * h i := by
  refine (formula_10_45 (d.2 u (mem_univ _)) h).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  let z : (univ : Set LagrangianPoint) := ⟨u, mem_univ _⟩
  let A := (partialDerivativeMapping d i z).val
  have coefficient : lagrangianPartial L u i = A 1 := (numericalPartialDerivative d i z).deriv
  change A (h i) = _
  rw [coefficient, mul_comm]
  exact (congrArg A (mul_one (h i)).symm).trans (map_smul A (h i) 1)

-- The row of partial differences acts by the Euclidean inner
-- product. Cauchy–Schwarz bounds its operator norm on unit vectors.
theorem gradientDifferenceBound (d : differentiableOnOpenSet ℝ univ L)
    (u v : LagrangianPoint) :
    linearTransformationNorm
      (differentialAt (d.2 v (mem_univ _)) - differentialAt (d.2 u (mem_univ _))).val ≤
        ENNReal.ofReal ‖lagrangianGradient L v - lagrangianGradient L u‖ := by
  rw [(formula_10_26 _).1, (formula_10_26 _).2]
  apply iSup₂_le
  intro h unit
  apply ENNReal.ofReal_le_ofReal
  change ‖(differentialAt (d.2 v (mem_univ _))).val h -
    (differentialAt (d.2 u (mem_univ _))).val h‖ ≤ _
  rw [lagrangianDerivative_apply d, lagrangianDerivative_apply d, ← Finset.sum_sub_distrib]
  let w := lagrangianGradient L v - lagrangianGradient L u
  have bound := norm_inner_le_norm (𝕜 := ℝ) h w
  rw [unit, one_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at bound
  simp only [← sub_mul]
  exact bound

end
end Zorich.MathematicalAnalysis2.Chapter10
