import Zorich.MathematicalAnalysis2.Chapter10.FiniteDomainContinuity

namespace Zorich.MathematicalAnalysis2.Chapter10

variable (K : Type*) [RCLike K] (X Y : Type*) [NormedAddCommGroup X] [NormedSpace K X]
  [NormedAddCommGroup Y] [NormedSpace K Y]

-- PDF 77:9–10. The algebraic isomorphism and its inverse must
-- both be continuous for the given norms.
def p077_l09 : Prop := ∃ T : X ≃ₗ[K] Y, Continuous T ∧ Continuous T.symm

abbrev IsomorphicNormedSpaces := p077_l09

-- PDF 77:11. Match the vectors of two bases of equal length.
-- Exercise 1(a) applies to the resulting map in both directions.
theorem exercise_10_2_2_a [FiniteDimensional K X] [FiniteDimensional K Y]
    (sameDimension : Module.finrank K X = Module.finrank K Y) : p077_l09 K X Y := by
  let sourceBasis := Module.finBasis K X
  let targetBasis := Module.finBasisOfFinrankEq K Y sameDimension.symm
  let T := sourceBasis.equivFun.trans targetBasis.equivFun.symm
  refine ⟨T, ?_, ?_⟩
  · exact exercise_10_2_1_a (K := K) ⟨map_add T, map_smul T⟩
  exact exercise_10_2_1_a (K := K) ⟨map_add T.symm, map_smul T.symm⟩

abbrev NormedIsomorphismOfEqualFiniteDimension := @exercise_10_2_2_a

end Zorich.MathematicalAnalysis2.Chapter10
