import Zorich.MathematicalAnalysis2.Chapter10.RepeatedDifferential
import Zorich.MathematicalAnalysis2.Chapter10.SymmetricMultilinearPower

namespace Zorich.MathematicalAnalysis2.Chapter10

universe u
variable {K : Type*} [RCLike K] {X Y : Type u}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  {U : Set X} {f : X → Y} {x : X}

-- PDF 102:24–30. Fix the differential at x and vary only h.
-- By Proposition 1 it is symmetric, so the preceding example
-- leaves one slot free and contributes a factor equal to its order.
theorem formula_10_69 (n : ℕ) (member : x ∈ (definition_10_5_1 K U f (n + 1)).domain)
    (h : X) :
    ∃ d : definition_10_3_1 Set.univ (formula_10_68 n member) h K,
      differentialAt d = (n + 1) • lastArgumentAt (multilinearDifferential n member) h := by
  have symmetric := proposition_10_5_1 K n member
  obtain ⟨d, _, derivative⟩ := example_10_5_1 (multilinearDifferential n member) symmetric h
  exact ⟨d, derivative⟩

abbrev DerivativeOfRepeatedDifferential := @formula_10_69

end Zorich.MathematicalAnalysis2.Chapter10
