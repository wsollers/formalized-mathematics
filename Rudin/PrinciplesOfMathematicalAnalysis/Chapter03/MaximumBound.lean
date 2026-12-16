import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.Convergence

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open Filter Topology Set
noncomputable section

theorem bound_maximum_original {X : Type*} [MetricSpace X] (x : ℕ → X) (p : X)
    (N : ℕ) (h : ∀ n ≥ N, dist (x n) p < 1) (n : ℕ) :
    dist (x n) p ≤ (insert (1 : ℝ) ((Finset.range N).image fun i => dist (x i) p)).max'
      (Finset.insert_nonempty _ _) := by
  by_cases hn : n < N
  · apply Finset.le_max'
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem (fun i => dist (x i) p)
        (Finset.mem_range.mpr hn))
  · exact (h n (le_of_not_gt hn)).le.trans
      (by apply Finset.le_max'; exact Finset.mem_insert_self _ _)
noncomputable abbrev PrintedMaximumBound := @bound_maximum_original

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
