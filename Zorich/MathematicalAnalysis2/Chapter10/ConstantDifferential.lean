import Zorich.MathematicalAnalysis2.Chapter10.LinearityOfDifferentiation

namespace Zorich.MathematicalAnalysis2.Chapter10
open Asymptotics

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  (K : Type*) [RCLike K] [NormedSpace K X] [NormedSpace K Y]

-- PDF 80:35–41. Both values are y₀ for every increment staying in U.
-- Taking the zero operator therefore leaves the zero remainder.
theorem example_10_3_1 {U : Set X} {f : X → Y} {x : X} {y₀ : Y}
    (neighborhood : x ∈ interior U) (constant : ∀ u ∈ U, f u = y₀) :
    ∃ d : definition_10_3_1 U f x K, differentialAt d = 0 := by
  apply differentialOfExpansion (α := fun _ => 0) neighborhood
  refine ⟨?_, isLittleO_zero _ _⟩
  intro h member
  rw [constant _ member, constant x (interior_subset neighborhood), sub_self]
  exact (zero_add (0 : Y)).symm

abbrev DifferentialOfConstantMapping := @example_10_3_1

end Zorich.MathematicalAnalysis2.Chapter10
