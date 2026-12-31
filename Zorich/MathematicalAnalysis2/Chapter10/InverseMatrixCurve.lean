import Zorich.MathematicalAnalysis2.Chapter10.ImplicitDifferentialProduct
import Zorich.MathematicalAnalysis2.Chapter10.ImplicitMatrixInvertibility
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.NoncommRing

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Filter Topology Set
open scoped ContDiff

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {A : ℝ → X →L[ℝ] X} {t : ℝ} {U : Set ℝ}

-- Apply the linear term in §10.3 Example 6 to the velocity of A.
theorem inverseCurveVelocity (velocity : HasDerivAt A (deriv A t) t)
    (regular : A t ∈ invertibleOperators ℝ X X) :
    let B := operatorInverse ∘ A
    HasDerivAt B (-(B t * deriv A t * B t)) t := by
  obtain ⟨d, value⟩ := p085_l16 regular
  have same : differentialAt d = textbookOperator (inverseLinearPart (operatorInverse (A t))) := by
    apply Subtype.ext
    exact LinearMap.ext value
  have inverse : HasFDerivAt operatorInverse (inverseLinearPart (operatorInverse (A t))) (A t) := by
    apply operatorDerivativeOfExpansion (U := invertibleOperators ℝ X X)
    rw [← same]
    exact differentialAt_spec d
  exact inverse.comp_hasDerivAt t velocity

-- Differentiating either outside factor B contributes B A′ B A′ B.
-- Differentiating the middle factor A′ contributes −B A″ B.
theorem inverseCurveAcceleration (domain : IsOpen U) (member : t ∈ U)
    (smooth : ContDiffOn ℝ ∞ A U)
    (regular : ∀ s ∈ U, A s ∈ invertibleOperators ℝ X X) :
    let B := operatorInverse ∘ A
    HasDerivAt (deriv B)
      (2 * B t * (deriv A t * B t) ^ 2 - B t * deriv (deriv A) t * B t) t := by
  intro B
  obtain ⟨first, higher⟩ := (contDiffOn_infty_iff_deriv_of_isOpen domain).mp smooth
  have second := ((contDiffOn_infty_iff_deriv_of_isOpen domain).mp higher).1
  have velocity (s : ℝ) (inside : s ∈ U) :
      HasDerivAt B (-(B s * deriv A s * B s)) s :=
    inverseCurveVelocity ((first s inside).differentiableAt (domain.mem_nhds inside)).hasDerivAt
      (regular s inside)
  have along : deriv B =ᶠ[𝓝 t] -(B * deriv A * B) := by
    filter_upwards [domain.mem_nhds member] with s inside
    exact (velocity s inside).deriv
  have middle := ((second t member).differentiableAt (domain.mem_nhds member)).hasDerivAt
  have product := (((velocity t member).mul middle).mul (velocity t member)).neg
  have result := product.congr_of_eventuallyEq along
  simp only [Pi.mul_apply] at result
  convert result using 1 <;> first | rfl | noncomm_ring

-- PDF 122:10–12. The matrices act on ℝⁿ as in the question.
-- Their multiplication is composition in the same order.
theorem exercise_10_7_3_c {n : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (domain : IsOpen U) (member : t ∈ U) (smooth : ContDiffOn ℝ ∞ A U)
    (nonsingular : ∀ s ∈ U, (euclideanOperatorMatrix (A s)).det ≠ 0) :
    let B := operatorInverse ∘ A
    deriv (deriv B) t =
      2 * B t * (deriv A t * B t) ^ 2 - B t * deriv (deriv A) t * B t :=
  (inverseCurveAcceleration domain member smooth
    (fun s inside => (p119_l51 (A s)).mpr (nonsingular s inside))).deriv

abbrev SecondDerivativeOfInverseMatrixCurve := @exercise_10_7_3_c

end
end Zorich.MathematicalAnalysis2.Chapter10
