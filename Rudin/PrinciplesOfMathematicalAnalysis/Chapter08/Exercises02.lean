import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section
open scoped ENNReal

def exercise_8_2_array (i j : ℕ) : ℝ :=
  if i < j then 0 else if i = j then -1 else (1/2:ℝ)^(i-j)
noncomputable abbrev SignedTriangle := @exercise_8_2_array

theorem exercise_8_2_row (i : ℕ) : HasSum (SignedTriangle i) (-((1/2:ℝ)^i)) := by
  induction i with
  | zero =>
    convert! hasSum_single (f := SignedTriangle 0) 0 (fun j h => by
      simp [SignedTriangle,exercise_8_2_array,Nat.pos_of_ne_zero h]) using 1
  | succ i ih =>
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one,SignedTriangle,exercise_8_2_array,Nat.succ_lt_succ_iff,
      Nat.succ.injEq,Nat.succ_sub_succ_eq_sub,Nat.not_lt_zero,Nat.succ_ne_zero,↓reduceIte,
      Nat.sub_zero]
    rw [pow_succ,show -((1/2:ℝ)^i*(1/2)) - (1/2)^i*(1/2) = -((1/2)^i) by ring]
    exact ih
noncomputable abbrev SignedRowSum := @exercise_8_2_row

theorem exercise_8_2_column (j : ℕ) : HasSum (fun i => SignedTriangle i j) 0 := by
  induction j with
  | zero =>
    rw [← hasSum_nat_add_iff' 1]
    simp [SignedTriangle,exercise_8_2_array,pow_succ]
    simpa using hasSum_geometric_two.mul_right ((2:ℝ)⁻¹)
  | succ j ih =>
    rw [← hasSum_nat_add_iff' 1]
    simpa [SignedTriangle,exercise_8_2_array] using ih
noncomputable abbrev SignedColumnSum := @exercise_8_2_column

theorem exercise_8_2 :
    HasSum (fun i => ∑' j, SignedTriangle i j) (-2) ∧
    HasSum (fun j => ∑' i, SignedTriangle i j) 0 := by
  simp_rw [(exercise_8_2_row _).tsum_eq,(exercise_8_2_column _).tsum_eq]
  exact ⟨hasSum_geometric_two.neg,hasSum_zero⟩
noncomputable abbrev TriangularArray := @exercise_8_2

theorem exercise_8_3 (a : ℕ → ℕ → ℝ≥0∞) :
    (∑' i, ∑' j, a i j) = ∑' j, ∑' i, a i j := by
  exact ENNReal.tsum_comm
noncomputable abbrev NonnegativeDoubleSum := @exercise_8_3

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
