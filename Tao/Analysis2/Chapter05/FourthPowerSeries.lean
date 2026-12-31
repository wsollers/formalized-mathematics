import Tao.Analysis2.Chapter05.ParabolaFourierSeries

/-! Exercise 5.5.2(c), PDF 123. Each positive cosine frequency
contributes two equal exponential coefficients. Apply Plancherel
and subtract the energy of the constant coefficient. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Chapter04 Complex Filter Topology

theorem parabolaEnergyPair (k : ℕ) :
    ‖FourierTransform periodicParabola (k+1)‖^2 +
      ‖FourierTransform periodicParabola (-((k:ℤ)+1))‖^2 =
      (8 / firstSineZero ^ 4) * reciprocalPower 4 k := by
  obtain ⟨hp,hm⟩ := trigCoefficients parabolaContinuous (k+1)
  rw [(parabolaTrigCoefficients k).1,(parabolaTrigCoefficients k).2,mul_zero,
    sub_zero,Nat.cast_succ] at hp
  rw [(parabolaTrigCoefficients k).1,(parabolaTrigCoefficients k).2,mul_zero,
    add_zero,Nat.cast_succ] at hm
  rw [hp,hm,show 4 / ((firstSineZero:ℂ)^2 * ((k:ℂ)+1)^2) / 2 =
      ((4 / (firstSineZero^2 * ((k:ℝ)+1)^2) / 2:ℝ):ℂ) by push_cast; rfl,
    Complex.norm_of_nonneg (by positivity)]
  unfold reciprocalPower
  have hp₀ := p104_l06.1.ne'
  field_simp
  ring

theorem parabolaEnergyBand (N : ℕ) :
    ∑ n ∈ frequencyBand N, ‖FourierTransform periodicParabola n‖^2 =
      1 / 9 + (8 / firstSineZero ^ 4) * ∑ k ∈ Finset.range N, reciprocalPower 4 k := by
  rw [splitFrequencyBand,parabolaConstant,Finset.mul_sum]
  congr 1
  · norm_num [norm_div]
  · exact Finset.sum_congr rfl (fun k _ => parabolaEnergyPair k)

theorem exercise_5_5_2_c : HasSum (reciprocalPower 4) (firstSineZero^4 / 90) := by
  have ht := symmetricHasSum (extendedPlancherel parabolaContinuous).1
  simp only [parabolaEnergy,parabolaEnergyBand] at ht
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by unfold reciprocalPower; positivity)]
  have hv := (ht.sub_const (1/9)).mul_const (firstSineZero^4/8)
  have hp := p104_l06.1.ne'
  have h (x : ℝ) : (1/9 + 8/firstSineZero^4 * x - 1/9) * (firstSineZero^4/8) = x := by
    field_simp
    ring
  simpa only [h,show (1/5-1/9)*(firstSineZero^4/8) = firstSineZero^4/90 by ring] using hv

abbrev ReciprocalFourthPowerSum := exercise_5_5_2_c

end

end Tao.Analysis2.Chapter05
