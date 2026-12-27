import Lebl.GuideToCultivatingComplexAnalysis.AppendixA.Euclidean
import Lebl.GuideToCultivatingComplexAnalysis.AppendixA.MetricAxioms
import Lebl.GuideToCultivatingComplexAnalysis.AppendixA.FunctionDistance
import Lebl.GuideToCultivatingComplexAnalysis.AppendixA.GreatCircle
import Lebl.GuideToCultivatingComplexAnalysis.AppendixA.HausdorffDistance
import Lebl.GuideToCultivatingComplexAnalysis.AppendixA.SquareSummable

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.AppendixA
/-- Supplied solution of Exercise A.1.9(b). The hint gives finite
sums of squared differences. Each term lies below its sum, giving
separation. Apply the triangle inequality of Example A.1.4 to the
initial segments and pass to the limit using continuity of the
square root. -/
theorem exercise_A_1_9_b :
    MetricConditions (fun x y : SquareSummableSequences =>
      Real.sqrt (∑' i : ℕ, (x i - y i) ^ 2)) ∧
    ∀ x y : SquareSummableSequences, Summable (fun i : ℕ => (x i - y i) ^ 2) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, FiniteSquareDifferenceSum⟩
  · intro x y
    exact Real.sqrt_nonneg _
  · intro x y
    constructor
    · intro vanishes
      have zero : (∑' i : ℕ, (x i - y i) ^ 2) = 0 :=
        (Real.sqrt_eq_zero (tsum_nonneg fun _ => sq_nonneg _)).mp vanishes
      apply lp.ext
      funext i
      have bound := (FiniteSquareDifferenceSum x y).le_tsum i (fun _ _ => sq_nonneg _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((bound.trans_eq zero).antisymm (sq_nonneg _)))
    · rintro rfl
      simp
  · intro x y
    apply congrArg Real.sqrt
    apply tsum_congr
    intro i
    ring
  · intro x y z
    have limit (u v : SquareSummableSequences) :=
      (FiniteSquareDifferenceSum u v).tendsto_sum_tsum_nat.sqrt
    apply le_of_tendsto_of_tendsto (limit x z) ((limit x y).add (limit y z))
    apply Filter.Eventually.of_forall
    intro n
    let initial (u : SquareSummableSequences) : RealCoordinates n :=
      WithLp.toLp 2 (fun i : Fin n => u i.val)
    have formula (u v : SquareSummableSequences) :
        dist (initial u) (initial v) =
          Real.sqrt (∑ i ∈ Finset.range n, (u i - v i) ^ 2) := by
      rw [(EuclideanDistanceFormula n).2, ← Fin.sum_univ_eq_sum_range (fun i => (u i - v i) ^ 2)]
    have triangle := (EuclideanDistanceFormula n).1.2.2.2 (initial x) (initial y) (initial z)
    rw [formula, formula, formula] at triangle
    exact triangle
abbrev HilbertDistance := @exercise_A_1_9_b -- 236:68-71

end Lebl.GuideToCultivatingComplexAnalysis.AppendixA
