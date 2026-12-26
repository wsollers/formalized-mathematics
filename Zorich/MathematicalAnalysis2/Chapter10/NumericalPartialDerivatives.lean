import Zorich.MathematicalAnalysis2.Chapter10.ContinuousPartialDerivatives
import Zorich.MathematicalAnalysis2.Chapter10.ContinuousRealDerivative
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

variable {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))} {f : EuclideanSpace ℝ (Fin m) → ℝ}
  (d : differentiableOnOpenSet ℝ U f)

-- Apply the one-dimensional calculation of Example 1 at the
-- base point of the partial mapping with every other input fixed.
theorem numericalPartialDerivative (i : Fin m) (x : U) :
    HasDerivAt (definition_10_3_3 f x i) ((partialDerivativeMapping d i x).val 1) (x.val i) :=
  numericalDerivativeOfLinearPart
    (differentialAt_spec (proposition_10_3_3 (d.2 x x.property) i).choose)

-- PDF 94:23–26. Each partial differential on the line is multiplication
-- by the ordinary numerical partial derivative. As in (10.52) their
-- differences have the same norm as the differences of the coefficients.
theorem p094_l23 :
    formula_10_50 d.1 f ∈ p093_l15 ℝ d.1 ↔
      ∀ i, Continuous (fun x : U => deriv (definition_10_3_3 f x i) (x.val i)) := by
  rw [example_10_4_2 d]
  apply forall_congr'
  intro i
  letI := p093_l09 ℝ ℝ ℝ
  have equal (x y : U) :
      dist (partialDerivativeMapping d i y) (partialDerivativeMapping d i x) =
        dist (deriv (definition_10_3_3 f y i) (y.val i))
          (deriv (definition_10_3_3 f x i) (x.val i)) := by
    rw [dist_eq_norm, Real.dist_eq, (numericalPartialDerivative d i y).deriv,
      (numericalPartialDerivative d i x).deriv]
    exact (p093_l29 (partialDerivativeMapping d i y - partialDerivativeMapping d i x)).2
  rw [Metric.continuous_iff, Metric.continuous_iff]
  simp_rw [equal]

abbrev ContinuousNumericalPartialDerivatives := @p094_l23

end
end Zorich.MathematicalAnalysis2.Chapter10
