import Tao.Analysis2.Chapter05.SquareWaveInversion
import Tao.Analysis2.Chapter05.AbsoluteFourierSeries

/-! PDF 115. Take the limit of projection energies for the
square wave and sum the nonnegative terms over all integers. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

theorem p115_l44_plancherel :
    HasSum (fun n => ‖waveCoefficient n‖ ^ 2) (waveRootMeanSquare ^ 2) := by
  apply symmetricNonnegative (fun _ => sq_nonneg _)
  have energies := waveMeanSquareLimit.const_sub (1/2)
  simp only [partialWaveError, sub_sub_cancel, sub_zero, waveProjectionSum,
    corollary_5_3_6_norm] at energies
  rw [squareWaveEnergy]
  exact energies

abbrev SquareWavePlancherel := p115_l44_plancherel

end

end Tao.Analysis2.Chapter05
