import Tao.Analysis2.Chapter05.SquareWaveInversion
import Tao.Analysis2.Chapter05.SymmetricFrequencySums

/-! PDF 115. Take the limit of projection energies for the
square wave and sum the nonnegative terms over all integers. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Filter Topology

theorem waveEnergyLimit :
    Tendsto (fun N => ∑ n ∈ frequencyBand N, ‖waveCoefficient n‖ ^ 2) atTop
      (𝓝 (1/2 : ℝ)) := by
  have energies := waveMeanSquareLimit.const_sub (1/2)
  simp only [partialWaveError, sub_sub_cancel, sub_zero, waveProjectionSum,
    corollary_5_3_6_norm] at energies
  exact energies

theorem p115_l44_plancherel :
    HasSum (fun n => ‖waveCoefficient n‖ ^ 2) (waveRootMeanSquare ^ 2) := by
  rw [squareWaveEnergy]
  exact symmetricNonnegative (fun _ => sq_nonneg _) waveEnergyLimit

abbrev SquareWavePlancherel := p115_l44_plancherel

end

end Tao.Analysis2.Chapter05
