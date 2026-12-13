import Rudin.PrinciplesOfMathematicalAnalysis.Chapter07.Ascoli

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
open Filter Topology Set
noncomputable section
variable {X Y : Type*} {s : Set X} {a b x : ℝ}

variable [MetricSpace X]

theorem exercise_7_24_bound (a p x : X) : |dist x p - dist x a| ≤ dist a p := by
  rw [abs_sub_comm,dist_comm x a,dist_comm x p]
  exact abs_dist_sub_le _ _ _
noncomputable abbrev DistanceDifferenceBound := @exercise_7_24_bound

def exercise_7_24_map (a p : X) : BoundedContinuousFunction X ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => dist x p-dist x a,by fun_prop⟩
    (dist a p + dist a p) (fun x y => by
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans (add_le_add (exercise_7_24_bound a p x) (exercise_7_24_bound a p y)))
noncomputable abbrev DistanceFunction := @exercise_7_24_map

theorem exercise_7_24 (a : X) : Isometry (DistanceFunction a) := by
  apply Isometry.of_dist_eq
  intro p q
  apply le_antisymm
  · apply (BoundedContinuousFunction.dist_le dist_nonneg).mpr
    intro x
    change dist (dist x p-dist x a) (dist x q-dist x a) ≤ _
    rw [Real.dist_eq,sub_sub_sub_cancel_right,dist_comm x p,dist_comm x q]
    exact abs_dist_sub_le _ _ _
  have A := BoundedContinuousFunction.dist_coe_le_dist
    (f := DistanceFunction a p) (g := DistanceFunction a q) p
  change dist (dist p p-dist p a) (dist p q-dist p a) ≤ _ at A
  simpa [Real.dist_eq,sub_sub_sub_cancel_right,abs_of_nonneg dist_nonneg] using A
noncomputable abbrev DistanceEmbedding := @exercise_7_24

theorem exercise_7_24_complete (a : X) :
    let Y := closure (range (DistanceFunction a))
    CompleteSpace Y ∧ ∃ g : X → Y, Isometry g ∧ DenseRange g := by
  intro Y
  refine ⟨isClosed_closure.completeSpace_coe,
    inclusion subset_closure ∘ rangeFactorization (DistanceFunction a),?_,?_⟩
  · exact fun x y => exercise_7_24 a x y
  exact ((denseRange_inclusion_iff subset_closure).2 subset_rfl).comp
    rangeFactorization_surjective.denseRange (continuous_inclusion subset_closure)
noncomputable abbrev CompletionByDistanceFunctions := @exercise_7_24_complete
end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
