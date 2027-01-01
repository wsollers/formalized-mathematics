import Tao.Analysis2.Chapter05.ParabolaFourierSeries
import Tao.Analysis2.Chapter05.TrigFourierCoefficients

/-! Exercise 5.5.2(c), PDF 123. Each positive cosine frequency
contributes two equal exponential coefficients. Apply Plancherel
and subtract the energy of the constant coefficient. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Chapter04 Complex Filter Topology Set

theorem parabolaEnergy : ContinuousPeriodicNorm parabolaInput ^ 2 = 1/5 := by
  have sameIntegrand : EqOn (fun t => ‖periodicParabola t‖^2) (fun t => descendingLine t ^ 4)
      (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    intro t symmetricLimit
    dsimp only
    rw [parabolaFormula symmetricLimit,norm_real,Real.norm_eq_abs,sq_abs]
    ring
  rw [parabolaInput, (p111_l33 parabolaContinuous).2.1, squareIntegral,
    intervalIntegral.integral_congr sameIntegrand, descendingPowerIntegral]
  norm_num

theorem parabolaEnergyPair (k : ℕ) :
    ‖ContinuousFourierTransform parabolaInput (k+1)‖^2 +
      ‖ContinuousFourierTransform parabolaInput (-((k:ℤ)+1))‖^2 =
      (8 / firstSineZero ^ 4) * reciprocalPower 4 k := by
  have cosine := parabolaTrigCoefficients k
  have pair := cosineOnlyCoefficients parabolaContinuous cosine.2
  rw [cosine.1, Nat.cast_succ] at pair
  rw [parabolaInput, pair.1, pair.2, show 4 / ((firstSineZero:ℂ)^2 * ((k:ℂ)+1)^2) / 2 =
      ((4 / (firstSineZero^2 * ((k:ℝ)+1)^2) / 2:ℝ):ℂ) by push_cast; rfl,
    Complex.norm_of_nonneg (by positivity)]
  unfold reciprocalPower
  have piNonzero := p104_l06.1.ne'
  field_simp
  ring

theorem parabolaEnergyBand (N : ℕ) :
    ∑ n ∈ frequencyBand N, ‖ContinuousFourierTransform parabolaInput n‖^2 =
      1 / 9 + (8 / firstSineZero ^ 4) * ∑ k ∈ Finset.range N, reciprocalPower 4 k := by
  rw [splitFrequencyBand, parabolaConstant, Finset.mul_sum]
  congr 1
  · norm_num [norm_div]
  · exact Finset.sum_congr rfl (fun k _ => parabolaEnergyPair k)

theorem exercise_5_5_2_c : HasSum (reciprocalPower 4) (firstSineZero^4 / 90) := by
  have symmetricLimit := symmetricHasSum (theorem_5_5_4 parabolaInput).1
  simp only [parabolaEnergy,parabolaEnergyBand] at symmetricLimit
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by unfold reciprocalPower; positivity)]
  have scaledLimit := (symmetricLimit.sub_const (1/9)).mul_const (firstSineZero^4/8)
  have piNonzero := p104_l06.1.ne'
  have cancelScale (x : ℝ) : (1/9 + 8/firstSineZero^4 * x - 1/9) * (firstSineZero^4/8) = x := by
    field_simp
    ring
  simpa only [cancelScale, show (1/5-1/9)*(firstSineZero^4/8) = firstSineZero^4/90 by ring] using scaledLimit

abbrev ReciprocalFourthPowerSum := exercise_5_5_2_c

end

end Tao.Analysis2.Chapter05
