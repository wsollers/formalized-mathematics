import Tao.Analysis2.Chapter05.TentProfiles

/-! Exercise 5.2.3 (PDF 112–113). The normalized tent has mean
r and maximum one. Choose the width for a strictly positive offset,
then solve the two linear equations for the squares of the norms. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Set Tao.Analysis1.Chapter11

variable {f : ℝ → ℂ} {A B : ℝ}

theorem p111_l70 (hf : ContinuousPeriodic f) :
    0 ≤ PeriodicNorm f ∧ PeriodicNorm f ≤ PeriodicSup f := by
  have hb := (norm_nonneg _).trans (periodicSupBound hf 0)
  refine ⟨extendedNormNonneg _,le_of_sq_le_sq ?_ hb⟩
  rw [(extendedNormFormula hf).2.1]
  have hc := RIcc (show (0:ℝ) ≤ 1 by norm_num) (PeriodicSup f ^ 2)
  rw [sub_zero,mul_one] at hc
  exact (continuousRealIntegral zero_le_one (hf.2.norm.pow 2)).mono hc (fun x _ =>
    pow_le_pow_left₀ (norm_nonneg _) (periodicSupBound hf x) _)

abbrev RootMeanSquareLeSup := @p111_l70

theorem exercise_5_2_3_bound (hf : ContinuousPeriodic f) (hne : f ≠ 0) :
    0 < PeriodicNorm f ∧ PeriodicNorm f ≤ PeriodicSup f :=
  ⟨(extendedNormNonneg _).lt_of_ne (fun h => hne ((lemma_5_2_7_a hf).mp h.symm)),(p111_l70 hf).2⟩

abbrev PositiveRootMeanSquareBound := @exercise_5_2_3_bound

theorem exercise_5_2_3_hint (ha : 0 < A) (hab : A ≤ B) :
    ∃ r c d : ℝ, TentFits (1/2) r ∧ 0 < c ∧ 0 ≤ d ∧ (A < B → 0 < d) ∧
      c+d*r = A^2 ∧ c+d = B^2 := by
  have hb := ha.trans_le hab
  let r := A^2 / (2 * B^2)
  have hr : 0 < r := by unfold r; positivity
  have hl : r ≤ 1/2 := by
    unfold r
    rw [div_le_iff₀ (show (0:ℝ) < 2 * B^2 by positivity)]
    nlinarith [pow_le_pow_left₀ ha.le hab 2]
  have hp : 0 < 1-r := by linarith
  have he : r*B^2 = A^2/2 := by unfold r; field_simp
  refine ⟨r,(A^2-r*B^2)/(1-r),(B^2-A^2)/(1-r),⟨hr,hl,by linarith⟩,
    div_pos (by nlinarith [sq_pos_of_pos ha]) hp,
    div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ha.le hab 2)) hp.le,
    fun h => div_pos (by nlinarith) hp,?_,?_⟩
  · field_simp
    ring
  · field_simp
    ring

abbrev ChooseTentProfileParameters := @exercise_5_2_3_hint

theorem exercise_5_2_3 (ha : 0 < A) (hab : A ≤ B) :
    ∃ f, ContinuousPeriodic f ∧ f ≠ 0 ∧ PeriodicNorm f = A ∧ PeriodicSup f = B := by
  obtain ⟨r,c,d,h,hc,hd,_,hA,hB⟩ := exercise_5_2_3_hint ha hab
  have hf := tentProfileContinuous h c d
  have hn := tentProfileMean h hc.le hd
  have hs := tentProfileSup h c hd
  rw [hA,Real.sqrt_sq ha.le] at hn
  rw [hB,Real.sqrt_sq (ha.le.trans hab)] at hs
  exact ⟨_,hf,fun he => ha.ne' (hn.symm.trans ((lemma_5_2_7_a hf).mpr he)),hn,hs⟩

abbrev PrescribedRootMeanSquareAndSup := @exercise_5_2_3

end

end Tao.Analysis2.Chapter05
