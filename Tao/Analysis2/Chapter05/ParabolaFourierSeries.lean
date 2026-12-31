import Tao.Analysis2.Chapter05.ParabolaCoefficients

/-! Exercise 5.5.2(a) and (b), PDF 123. Absolute convergence
of the cosine coefficients gives uniform inversion. Evaluate at
the origin to determine the reciprocal square sum. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Chapter01 Chapter03 Chapter04 Complex Filter Topology

def parabolaSeries (N : ℕ) (x : ℝ) : ℂ :=
  1/3 + ∑ k ∈ Finset.range N, 4 / ((firstSineZero:ℂ)^2 * ((k:ℂ)+1)^2) * cosineWave (k+1) x

theorem parabolaConstantCosine : cosineCoefficient periodicParabola 0 / 2 = 1/3 := by
  obtain ⟨hp,hm⟩ := continuousTrigCoefficients parabolaInput 0
  rw [Nat.cast_zero,parabolaConstant] at hp
  rw [Nat.cast_zero,neg_zero,parabolaConstant] at hm
  dsimp only [parabolaInput] at hp hm
  linear_combination -(hp+hm)/2

theorem parabolaPartialSums (N : ℕ) : trigFourierSum N periodicParabola = parabolaSeries N := by
  funext x
  simp only [trigFourierSum,parabolaConstantCosine,fun k => (parabolaTrigCoefficients k).1,
    fun k => (parabolaTrigCoefficients k).2,zero_mul,add_zero,parabolaSeries]

theorem cosineSummable : Summable (fun k : ℕ => ‖cosineCoefficient periodicParabola (k+1)‖) := by
  have hs := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (show 1 < (2:ℕ) by decide))
  apply (hs.mul_left (4/firstSineZero^2)).congr
  intro k
  rw [(parabolaTrigCoefficients k).1,
    show 4 / ((firstSineZero:ℂ)^2 * ((k:ℂ)+1)^2) =
      ((4 / (firstSineZero^2 * ((k:ℝ)+1)^2):ℝ):ℂ) by push_cast; rfl,
    Complex.norm_of_nonneg (by positivity)]
  push_cast
  rw [div_mul_eq_div_div]
  ring

theorem exercise_5_5_2_a : UniformLimitIn dist parabolaSeries periodicParabola := by
  have hs : Summable (fun k : ℕ => ‖sineCoefficient periodicParabola (k+1)‖) := by
    simp_rw [fun k => (parabolaTrigCoefficients k).2,norm_zero]
    exact summable_zero
  have ht := exercise_5_5_1_b parabolaContinuous cosineSummable hs
  simpa only [parabolaPartialSums] using ht

abbrev PeriodicQuadraticSeries := exercise_5_5_2_a

def reciprocalPower (p k : ℕ) := (1:ℝ) / ((k:ℝ)+1)^p

theorem parabolaSeriesOrigin (N : ℕ) :
    (parabolaSeries N 0).re = 1/3 + 4/firstSineZero^2 *
      ∑ k ∈ Finset.range N, reciprocalPower 2 k := by
  rw [parabolaSeries,add_re,re_sum,Finset.mul_sum]
  congr 1
  · norm_num
  · apply Finset.sum_congr rfl
    intro k _
    rw [cosineWave,angle,mul_zero,theorem_4_7_2_e.2,ofReal_one,mul_one,
      show 4 / ((firstSineZero:ℂ)^2 * ((k:ℂ)+1)^2) =
        ((4 / (firstSineZero^2 * ((k:ℝ)+1)^2):ℝ):ℂ) by push_cast; rfl,ofReal_re]
    unfold reciprocalPower
    rw [div_mul_eq_div_div]
    ring

theorem exercise_5_5_2_b : HasSum (reciprocalPower 2) (firstSineZero^2 / 6) := by
  have ht := convergenceBridge.mp (exercise_3_2_2_a (distLaws ℂ) exercise_5_5_2_a 0)
  have he : periodicParabola 0 = 1 := by
    rw [parabolaFormula (Set.left_mem_Icc.mpr zero_le_one)]
    norm_num [descendingLine]
  rw [he] at ht
  have hr := (continuous_re.tendsto _).comp ht
  simp only [Function.comp_def,parabolaSeriesOrigin,one_re] at hr
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by unfold reciprocalPower; positivity)]
  have hv := (hr.sub_const (1/3)).mul_const (firstSineZero^2/4)
  have hp := p104_l06.1.ne'
  have h (x : ℝ) : (1/3 + 4/firstSineZero^2 * x - 1/3) * (firstSineZero^2/4) = x := by
    field_simp
    ring
  simpa only [h,show (1-1/3)*(firstSineZero^2/4) = firstSineZero^2/6 by ring] using hv

abbrev ReciprocalSquareSum := exercise_5_5_2_b

end

end Tao.Analysis2.Chapter05
