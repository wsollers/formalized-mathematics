import Tao.Analysis2.Chapter05.MeanSquareIncomplete

/-! Exercise 5.2.6 (PDF 113). Fix the peak and narrow its support
to lose pointwise convergence despite vanishing mean square. Then
move a normalized peak toward zero so each point eventually misses it. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Chapter01 Chapter03 Filter Topology

def periodicZero : PeriodicMap := asPeriodic (p109_l18 0)

theorem meanSquareToZero (f : PeriodicMap) :
    MeanSquareDistance f periodicZero = ContinuousPeriodicNorm ⟨values f, f.property⟩ := by
  apply congrArg ContinuousPeriodicNorm
  apply Subtype.ext
  exact sub_zero (values f)

theorem fixedFits (n : ℕ) : TentFits (1/2) (smallWidth n ^ 2) := by
  obtain ⟨hl,hu⟩ := widthBounds n
  exact ⟨by positivity,by nlinarith,by nlinarith⟩

def fixedPeak (n : ℕ) : PeriodicMap :=
  asPeriodic (tentProfileContinuous (fixedFits n) 0 (smallWidth n)⁻¹)

theorem fixedPeakNorm (n : ℕ) :
    MeanSquareDistance (fixedPeak n) periodicZero = Real.sqrt (smallWidth n) := by
  have hp := (widthBounds n).1
  rw [meanSquareToZero]
  have he := tentProfileMean (fixedFits n) (le_refl (0:ℝ)) (inv_nonneg.mpr hp.le)
  rwa [zero_add,show (smallWidth n)⁻¹ * smallWidth n ^ 2 = smallWidth n by field_simp] at he

theorem fixedPeakLarge (n : ℕ) : 1 ≤ ‖values (fixedPeak n) (1/2)‖ := by
  have he : values (fixedPeak n) (1/2) = (Real.sqrt (0 + (smallWidth n)⁻¹) : ℂ) :=
    tentProfilePeak (fixedFits n) _ _
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),zero_add]
  obtain ⟨hl,hu⟩ := widthBounds n
  apply Real.one_le_sqrt.mpr
  rw [← one_div,le_div_iff₀ hl,one_mul]
  linarith

theorem exercise_5_2_6_c :
    ConvergesIn MeanSquareDistance 1 fixedPeak periodicZero ∧
    ¬ PointwiseIn dist (fun n => values (fixedPeak n)) (values periodicZero) := by
  constructor
  · rw [(p053_l03 exercise_5_2_4 ..).1]
    simp_rw [fixedPeakNorm]
    simpa only [Real.sqrt_zero] using widthLimit.sqrt
  · intro h
    obtain ⟨N,_,hN⟩ := h (1/2) (1/2) (by norm_num)
    have ht : dist (values (fixedPeak N) (1/2)) 0 ≤ 1/2 := hN N le_rfl
    rw [dist_zero_right] at ht
    linarith [fixedPeakLarge N]

abbrev MeanSquareWithoutPointwise := exercise_5_2_6_c

theorem exercise_5_2_6_b :
    ConvergesIn MeanSquareDistance 1 fixedPeak periodicZero ∧
    ¬ UniformLimitIn dist (fun n => values (fixedPeak n)) (values periodicZero) :=
  ⟨exercise_5_2_6_c.1,fun h => exercise_5_2_6_c.2 (exercise_3_2_2_a (distLaws ℂ) h)⟩

abbrev MeanSquareWithoutUniform := exercise_5_2_6_b

theorem movingFits (n : ℕ) : TentFits (smallWidth n) (smallWidth n) :=
  ⟨(widthBounds n).1,le_rfl,by linarith [(widthBounds n).2]⟩

def movingPeak (n : ℕ) : PeriodicMap :=
  asPeriodic (tentProfileContinuous (movingFits n) 0 (smallWidth n)⁻¹)

theorem movingPeakNorm (n : ℕ) : MeanSquareDistance (movingPeak n) periodicZero = 1 := by
  have hp := (widthBounds n).1
  rw [meanSquareToZero]
  have he := tentProfileMean (movingFits n) (le_refl (0:ℝ)) (inv_nonneg.mpr hp.le)
  rwa [zero_add,inv_mul_cancel₀ hp.ne',Real.sqrt_one] at he

theorem exercise_5_2_6_d :
    PointwiseIn dist (fun n => values (movingPeak n)) (values periodicZero) ∧
    ¬ ConvergesIn MeanSquareDistance 1 movingPeak periodicZero := by
  constructor
  · intro x
    apply convergenceBridge.mpr
    apply tendsto_const_nhds.congr'
    have hv : ∀ᶠ n in atTop, Int.fract x ≤ smallWidth n - smallWidth n ∨
        smallWidth n + smallWidth n ≤ Int.fract x := by
      rcases (Int.fract_nonneg x).eq_or_lt with h|h
      · exact .of_forall fun n => .inl (by rw [sub_self,h])
      · filter_upwards [widthLimit.eventually (gt_mem_nhds (half_pos h))] with n hn
        exact .inr (by linarith)
    filter_upwards [hv] with n hn
    change (0:ℂ) = (Real.sqrt (0 + (smallWidth n)⁻¹ *
      tent (smallWidth n) (smallWidth n) (Int.fract x)):ℂ)
    simp [tentOutside (movingFits n) hn]
  · intro h
    obtain ⟨N,_,hN⟩ := h (1/2) (by norm_num)
    have ht := hN N le_rfl
    rw [movingPeakNorm] at ht
    norm_num at ht

abbrev PointwiseWithoutMeanSquare := exercise_5_2_6_d

abbrev remark_5_2_9 := And.intro exercise_5_2_6_b
  (And.intro exercise_5_2_6_c exercise_5_2_6_d)
abbrev DistinguishConvergenceModes := remark_5_2_9

end

end Tao.Analysis2.Chapter05
