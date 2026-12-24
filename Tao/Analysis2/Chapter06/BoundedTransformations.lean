import Tao.Analysis2.Chapter06.MatrixCorrespondence

/-! Exercise 6.1.4 (PDF 132). Sum absolute matrix entries and
apply the triangle inequality in each output coordinate. The
printed choice vanishes for the zero matrix. Increase the bound
by one to satisfy strict positivity in every case. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Chapter01

variable {m n : ℕ} [NeZero m] [NeZero n]
variable {T : RowVector n → RowVector m}

def entrySum (A : RealMatrix m n) := ∑ i, ∑ j, |A i j|

theorem coordinateLeNorm (x : RowVector n) (j : Fin n) : |x j| ≤ ‖x‖ := by
  rw [← dist_zero_right,euclideanBridge]
  simpa using coordinate_le_euclidean x.ofLp (0 : RowVector n).ofLp j

theorem normLeTaxicab (x : RowVector n) : ‖x‖ ≤ ∑ i, |x i| := by
  rw [← dist_zero_right,euclideanBridge]
  simpa [taxicabDistance] using (equation_1_1 x.ofLp (0 : RowVector n).ofLp).1

theorem exercise_6_1_4_estimate (A : RealMatrix m n) (x : RowVector n) :
    ‖matrixAction A x‖ ≤ entrySum A * ‖x‖ := by
  apply le_trans (normLeTaxicab _)
  rw [entrySum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [p130_l03,Finset.sum_mul]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (coordinateLeNorm x j) (abs_nonneg _)

abbrev SumOfEntriesBound := @exercise_6_1_4_estimate

theorem p132_l16_counterexample : LinearTransformation (matrixAction (0 : RealMatrix 1 1)) ∧
    ¬ 0 < entrySum (0 : RealMatrix 1 1) :=
  ⟨p130_l15 _,by simp [entrySum]⟩

abbrev ZeroMatrixBoundFailsPositivity := p132_l16_counterexample

theorem p132_l16_corrected (A : RealMatrix m n) :
    0 < entrySum A + 1 ∧ ∀ x, ‖matrixAction A x‖ ≤ (entrySum A + 1) * ‖x‖ := by
  have h : 0 ≤ entrySum A := by unfold entrySum; positivity
  exact ⟨by linarith,fun x => (exercise_6_1_4_estimate A x).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))⟩

abbrev PositiveEntryBound := @p132_l16_corrected

theorem exercise_6_1_4_bound (hT : LinearTransformation T) :
    ∃ M : ℝ, 0 < M ∧ ∀ x, ‖T x‖ ≤ M * ‖x‖ := by
  obtain ⟨A,he,_⟩ := lemma_6_1_13 hT
  rw [he]
  exact ⟨_,p132_l16_corrected A⟩

abbrev LinearTransformationBound := @exercise_6_1_4_bound

theorem transformationLipschitz (hT : LinearTransformation T) :
    ∃ M : ℝ, 0 < M ∧ ∀ x y, dist (T x) (T y) ≤ M * dist x y := by
  obtain ⟨M,hM,h⟩ := exercise_6_1_4_bound hT
  refine ⟨M,hM,fun x y => ?_⟩
  have he : T (x-y) = T x - T y := map_sub (asLinearMap hT) _ _
  rw [dist_eq_norm,dist_eq_norm,← he]
  exact h _

theorem exercise_6_1_4 (hT : LinearTransformation T) :
    (∃ M : ℝ, 0 < M ∧ ∀ x, ‖T x‖ ≤ M * ‖x‖) ∧ Continuous T := by
  obtain ⟨M,hM,h⟩ := transformationLipschitz hT
  refine ⟨exercise_6_1_4_bound hT,Metric.continuous_iff.mpr (fun x ε hε =>
    ⟨ε/M,div_pos hε hM,fun y hy => ?_⟩)⟩
  exact (h y x).trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hM).mp hy)

abbrev LinearTransformationContinuous := @exercise_6_1_4

def asContinuousLinearMap (hT : LinearTransformation T) : RowVector n →L[ℝ] RowVector m :=
  ⟨asLinearMap hT,(exercise_6_1_4 hT).2⟩

end

end Tao.Analysis2.Chapter06
