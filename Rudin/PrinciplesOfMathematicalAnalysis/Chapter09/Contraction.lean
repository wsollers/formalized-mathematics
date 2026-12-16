import Mathlib.Topology.MetricSpace.Contracting

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

open scoped NNReal
variable {X : Type*} [MetricSpace X] {f : X → X} {K : ℝ≥0}

theorem definition_9_22 (f : X → X) :
    (∃ c : ℝ, c < 1 ∧ ∀ x y, dist (f x) (f y) ≤ c * dist x y) ↔
    ∃ K : ℝ≥0, ContractingWith K f := by
  constructor
  · rintro ⟨c, h, d⟩
    refine ⟨⟨max c 0, le_max_right _ _⟩, max_lt h zero_lt_one, LipschitzWith.of_dist_le_mul
      fun x y => (d x y).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (le_max_left c 0) dist_nonneg
  · rintro ⟨k, a⟩
    exact ⟨k, a.1, a.dist_le_mul⟩
noncomputable abbrev ContractionCriterion := @definition_9_22

theorem helper_empty_contraction (X : Type*) [MetricSpace X] [IsEmpty X] :
    CompleteSpace X ∧ ContractingWith 0 (id : X → X) ∧ ¬∃ x : X, id x = x := by
  exact ⟨inferInstance, ⟨zero_lt_one, LipschitzWith.of_dist_le_mul fun x => isEmptyElim x⟩,
    fun ⟨x, _⟩ => isEmptyElim x⟩
noncomputable abbrev EmptyContraction := @helper_empty_contraction

theorem theorem_9_23 [CompleteSpace X] [Nonempty X] (h : ContractingWith K f) :
    ∃! x, f x = x := ⟨_, h.fixedPoint_isFixedPt, fun _ hx => h.fixedPoint_unique hx⟩
noncomputable abbrev ContractionFixedPoint := @theorem_9_23

theorem theorem_9_23_iteration [CompleteSpace X] [Nonempty X] (h : ContractingWith K f) (x : X) :
    UniformContinuous f ∧ CauchySeq (fun n => f^[n] x) ∧
    Tendsto (fun n => f^[n] x) atTop (𝓝 (h.fixedPoint f)) ∧
    ∀ n : ℕ, dist (f^[n] x) (f^[n+1] x) ≤ dist x (f x) * (K:ℝ)^n ∧
      dist (f^[n] x) (h.fixedPoint f) ≤ dist x (f x) * (K:ℝ)^n / (1 - K) :=
  ⟨h.toLipschitzWith.uniformContinuous, (h.tendsto_iterate_fixedPoint x).cauchySeq,
    h.tendsto_iterate_fixedPoint x, fun n =>
      ⟨h.toLipschitzWith.dist_iterate_succ_le_geometric x n, h.apriori_dist_iterate_fixedPoint_le x n⟩⟩
noncomputable abbrev ContractionIteration := @theorem_9_23_iteration

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
