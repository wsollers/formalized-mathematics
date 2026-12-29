import Tao.Analysis2.Chapter05.TentProfiles

/-! Exercise 5.2.3 (PDF 112–113). The normalized tent has mean
r and maximum one. Choose the width for a strictly positive offset,
then solve the two linear equations for the squares of the norms. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

variable {f : ℝ → ℂ} {A B : ℝ}

theorem extendedNormLeSup (periodic : ContinuousPeriodic f) :
    0 ≤ PeriodicNorm f ∧ PeriodicNorm f ≤ PeriodicSup f := by
  rw [periodicNormExtension ⟨f, periodic⟩]
  exact p111_l70 periodic

theorem exercise_5_2_3 (ha : 0 < A) (hab : A ≤ B) :
    ∃ f, ContinuousPeriodic f ∧ f ≠ 0 ∧ PeriodicNorm f = A ∧ PeriodicSup f = B := by
  obtain ⟨r,c,d,h,hc,hd,_,hA,hB⟩ := exercise_5_2_3_hint ha hab
  have hf := tentProfileContinuous h c d
  have hn := tentProfileMean h hc.le hd
  have hs := tentProfileSup h c hd
  rw [hA,Real.sqrt_sq ha.le] at hn
  rw [hB,Real.sqrt_sq (ha.le.trans hab)] at hs
  exact ⟨_,hf,fun he => ha.ne' (hn.symm.trans ((extendedNormDefinite hf).mpr he)),hn,hs⟩

abbrev PrescribedRootMeanSquareAndSup := @exercise_5_2_3

end

end Tao.Analysis2.Chapter05
