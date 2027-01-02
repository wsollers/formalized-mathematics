import Lebl.GuideToCultivatingComplexAnalysis.AppendixA.Sequences
import Lebl.GuideToCultivatingComplexAnalysis.AppendixA.Cauchy
import Lebl.GuideToCultivatingComplexAnalysis.AppendixA.OpenCovers

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.AppendixA

/-- Fix a coordinate k. The same index M works for it
because its absolute error is bounded by the Euclidean
distance, as in the square root estimate on p. 250. -/
theorem p250_l24 {n : ℕ} {u : ℕ → RealCoordinates n} (cauchy : CauchySeq u) (k : Fin n) :
    CauchySeq (fun j => u j k) := by
  apply CauchyTailTest.mpr
  intro ε positive
  obtain ⟨M, close⟩ := CauchyTailTest.mp cauchy ε positive
  refine ⟨M, ?_⟩
  intro i lateI j lateJ
  rw [Real.dist_eq]
  exact (CoordinateDistanceBound (u i) (u j) k).trans_lt (close i lateI j lateJ)
abbrev CauchyCoordinates := @p250_l24 -- 250:23-43

/-- Proposition A.4.4. Apply completeness of ℝ to each
coordinate sequence, then use Proposition A.3.8 to assemble
the coordinate limits into a Euclidean limit. -/
theorem proposition_A_4_4 (n : ℕ) : CompleteSpace (RealCoordinates n) := by
  apply CompletenessBySequences.mpr
  intro u cauchy
  apply (AssembleCoordinateLimits u).mpr
  intro k
  exact CompletenessBySequences.mp (inferInstance : CompleteSpace ℝ)
    (fun j => u j k) (CauchyCoordinates cauchy k)
abbrev EuclideanCompleteByCoordinates := @proposition_A_4_4 -- 250:15-45

end Lebl.GuideToCultivatingComplexAnalysis.AppendixA
