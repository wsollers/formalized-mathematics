import Tao.Analysis2.Chapter05.AbsoluteFourierSeries
import Tao.Analysis2.Chapter05.ContinuousPlancherel

/-! Theorem 5.5.4 (PDF 121–122). Use the triangle inequality and
finite Plancherel, then squeeze the limiting energy. On PDF 122 the
lower bound must first be truncated at zero before squaring. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Filter Topology

variable {f : ℝ → ℂ}

theorem theorem_5_5_4 (hf : ContinuousPeriodic f) :
    HasSum (fun n => ‖FourierTransform f n‖^2) (PeriodicNorm f ^ 2) ∧
    Summable (fun n => |‖FourierTransform f n‖^2|) := by
  have hl := energyHasLimit ⟨f, hf⟩
  rw [p122_l59] at hl
  simp only [← extendedCoefficientEnergy, ← periodicNormExtension] at hl
  have hs : HasSum (fun n => ‖FourierTransform f n‖^2) (PeriodicNorm f ^ 2) :=
    symmetricNonnegative (fun _ => sq_nonneg _) hl
  exact ⟨hs,by simpa only [abs_of_nonneg (sq_nonneg (_ : ℝ))] using hs.summable⟩

abbrev PlancherelTheorem := @theorem_5_5_4

end

end Tao.Analysis2.Chapter05
