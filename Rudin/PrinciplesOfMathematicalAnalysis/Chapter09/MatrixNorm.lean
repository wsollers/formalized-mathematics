import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.OperatorNorm
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.Spaces

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

open Module Metric
local notation "E" n:max => EuclideanSpace ℝ (Fin n)
variable {n m k : ℕ}

def helper_entries (A : E n →L[ℝ] E m) (i : Fin m) (j : Fin n) :=
  A (EuclideanSpace.single j 1) i
noncomputable abbrev StandardEntries := @helper_entries

theorem matrices_9_9_estimate (A : E n →L[ℝ] E m) (x : E n) :
    ‖A x‖ ^ 2 ≤ (∑ i, ∑ j, helper_entries A i j ^ 2) * ‖x‖ ^ 2 := by
  have q (i : Fin m) : A x i = ∑ j, helper_entries A i j * x j := by
    have e := congrArg A (definition_9_1_standard n x)
    rw [map_sum] at e
    conv_lhs => rw [← e]
    simp [helper_entries, mul_comm]
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by
    rw [q i]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
noncomputable abbrev MatrixSchwarz := @matrices_9_9_estimate

theorem matrices_9_9_norm (A : E n →L[ℝ] E m) :
    ‖A‖ ≤ Real.sqrt (∑ i, ∑ j, helper_entries A i j ^ 2) := by
  apply A.opNorm_le_bound (Real.sqrt_nonneg _)
  intro x
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    sq_nonneg _)]
  exact matrices_9_9_estimate A x
noncomputable abbrev MatrixNormBound := @matrices_9_9_norm

theorem matrices_9_9_continuous {S : Type*} [TopologicalSpace S] (A : S → E n →L[ℝ] E m)
    (h : ∀ i j, Continuous fun p => helper_entries (A p) i j) : Continuous A := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let g := fun q => Real.sqrt (∑ i, ∑ j, (helper_entries (A q) i j -
    helper_entries (A p) i j)^2)
  have C : Continuous g := by unfold g; fun_prop
  have Z : g p = 0 := by simp [g]
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have H := C.tendsto p
  rw [Z] at H
  exact squeeze_zero (fun _ => norm_nonneg _) (fun q => matrices_9_9_norm (A q - A p)) H
noncomputable abbrev ContinuousMatrixFamily := @matrices_9_9_continuous

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
