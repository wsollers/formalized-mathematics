import Zorich.MathematicalAnalysis2.Chapter10.FiniteDomainContinuity
import Zorich.MathematicalAnalysis2.Chapter10.EllipsoidAxes

namespace Zorich.MathematicalAnalysis2.Chapter10

-- PDF 77:19–20. Keep the arity separate from the dimension n.
-- By Exercise 1(b) finite dimension already gives joint continuity,
-- so the hypothesis at one point can be dropped in the proof.
theorem exercise_10_2_3 {n arity : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : (Fin arity → EuclideanCoordinates n) → Y} (linear : definition_10_2_2 ℝ A) :
    (∃ x, ContinuousAt A x) → ∀ x, ContinuousAt A x := by
  intro _ x
  have everywhere : Continuous A := exercise_10_2_1_b linear
  exact everywhere.continuousAt

abbrev EuclideanMultilinearContinuityEverywhere := @exercise_10_2_3

end Zorich.MathematicalAnalysis2.Chapter10
