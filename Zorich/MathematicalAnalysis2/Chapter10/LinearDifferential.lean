import Zorich.MathematicalAnalysis2.Chapter10.LinearityOfDifferentiation

namespace Zorich.MathematicalAnalysis2.Chapter10
open Asymptotics

variable {K : Type*} [RCLike K] {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]

-- PDF 80:42–81:6. The stated map has domain X, so x is arbitrary in X.
-- Additivity makes the increment exactly f(h), with no remainder.
theorem example_10_3_2 (f : continuousLinearSubspace K X Y) (x : X) :
    ∃ d : definition_10_3_1 Set.univ f.val x K, differentialAt d = f := by
  have inside : x ∈ interior (Set.univ : Set X) := by simp
  apply differentialOfExpansion (α := fun _ => 0) inside
  refine ⟨?_, isLittleO_zero _ _⟩
  intro h _
  rw [map_add, add_sub_cancel_left, add_zero]

abbrev DifferentialOfContinuousLinearMapping := @example_10_3_2

end Zorich.MathematicalAnalysis2.Chapter10
