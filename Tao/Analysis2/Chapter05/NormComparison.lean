import Tao.Analysis2.Chapter05.TentProfiles

/-! Exercise 5.2.3 (PDF 112–113). The normalized tent has mean
r and maximum one. Choose the width for a strictly positive offset,
then solve the two linear equations for the squares of the norms. -/

namespace Tao.Analysis2.Chapter05

/-- Exercise 5.2.3, PDF 112–113. Choose a tent and apply the square
root to its affine transform. For equal norms the transform is constant. -/
theorem exercise_5_2_3 {A B : ℝ} (positive : 0 < A) (ordered : A ≤ B) :
    ∃ f : ContinuousPeriodicFunction, f.val ≠ 0 ∧
      ContinuousPeriodicNorm f = A ∧ PeriodicSup f.val = B := by
  obtain ⟨radius, c, d, fits, offset, slope, _, mean, peak⟩ :=
    exercise_5_2_3_hint positive ordered
  have periodic := tentProfileContinuous fits c d
  have rootMeanSquare := tentProfileMean fits offset.le slope
  have maximum := tentProfileSup fits c slope
  rw [mean, Real.sqrt_sq positive.le] at rootMeanSquare
  rw [peak, Real.sqrt_sq (positive.le.trans ordered)] at maximum
  refine ⟨⟨_, periodic⟩, ?_, rootMeanSquare, maximum⟩
  intro identicallyZero
  exact positive.ne' (rootMeanSquare.symm.trans ((lemma_5_2_7_a periodic).mpr identicallyZero))

abbrev PrescribedRootMeanSquareAndSup := @exercise_5_2_3

end Tao.Analysis2.Chapter05
