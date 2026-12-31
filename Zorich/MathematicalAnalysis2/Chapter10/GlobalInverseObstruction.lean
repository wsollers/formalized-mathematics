import Zorich.MathematicalAnalysis2.Chapter10.ImplicitMatrixInvertibility
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open scoped ContDiff

namespace BoundedArctangent

abbrev Line := EuclideanSpace ℝ (Fin 1)
def coordinate : Line ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)
def curve (x : Line) : Line := coordinate.symm (Real.arctan (coordinate x))

-- In one dimension the derivative is multiplication by 1/(1+x²).
theorem derivative (x : Line) :
    fderiv ℝ curve x = (1 + coordinate x ^ 2)⁻¹ • ContinuousLinearMap.id ℝ Line := by
  have inner := (Real.hasDerivAt_arctan' (coordinate x)).hasFDerivAt.comp x
    coordinate.hasFDerivAt
  have outer := coordinate.symm.hasFDerivAt.comp x inner
  rw [show fderiv ℝ curve x = _ from outer.fderiv]
  apply ContinuousLinearMap.ext
  intro h
  apply coordinate.injective
  simp [ContinuousLinearMap.comp_apply, smul_eq_mul, mul_comm]

theorem regular (x : Line) :
    fderiv ℝ curve x ∈ invertibleOperators ℝ Line Line ∧
      ‖operatorInverse (fderiv ℝ curve x)‖ = 1 + coordinate x ^ 2 := by
  let c := 1 + coordinate x ^ 2
  have positive : 0 < c := by unfold c; positivity
  let inverse := c • ContinuousLinearMap.id ℝ Line
  have left : Function.LeftInverse inverse (fderiv ℝ curve x) := by
    intro h
    rw [derivative]
    exact smul_inv_smul₀ positive.ne' h
  have right : Function.RightInverse inverse (fderiv ℝ curve x) := by
    intro h
    rw [derivative]
    exact inv_smul_smul₀ positive.ne' h
  refine ⟨⟨inverse,left,right⟩, ?_⟩
  rw [operatorInverse_eq left right]
  unfold inverse
  rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_of_nonneg positive.le]

end BoundedArctangent
open BoundedArctangent

-- PDF 122:39–41. The printed lower bound holds with C = 1/2.
-- But the point with coordinate π/2 does not belong to the range.
theorem exercise_10_7_5_c_obstruction :
    ∃ f : Line → Line, ContDiff ℝ ∞ f ∧
      (∀ x, (euclideanOperatorMatrix (fderiv ℝ f x)).det ≠ 0) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ x, C < ‖operatorInverse (fderiv ℝ f x)‖) ∧
      ¬ Function.Bijective f := by
  refine ⟨curve, ?_, fun x => (p119_l51 _).mp (regular x).1, ⟨1/2, by norm_num, ?_⟩, ?_⟩
  · exact coordinate.symm.contDiff.comp (Real.contDiff_arctan.comp coordinate.contDiff)
  · intro x
    rw [(regular x).2]
    linarith [sq_nonneg (coordinate x)]
  · intro bijective
    obtain ⟨x, hit⟩ := bijective.2 (coordinate.symm (Real.pi / 2))
    exact (Real.arctan_lt_pi_div_two (coordinate x)).ne (coordinate.symm.injective hit)

abbrev LowerBoundDoesNotGiveGlobalInverse := exercise_10_7_5_c_obstruction

end
end Zorich.MathematicalAnalysis2.Chapter10
