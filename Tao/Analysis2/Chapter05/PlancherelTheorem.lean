import Tao.Analysis2.Chapter05.AbsoluteFourierSeries
import Tao.Analysis2.Chapter05.ContinuousPlancherel

/-! Theorem 5.5.4 (PDF 121–122). Use the triangle inequality and
finite Plancherel, then squeeze the limiting energy. On PDF 122 the
lower bound must first be truncated at zero before squaring. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Filter Topology

variable {f : ℝ → ℂ} {ε : ℝ}

private theorem extendedLimitSuperiorBounds (periodic : ContinuousPeriodic f) (positive : 0 < ε) :
    (max 0 (PeriodicNorm f - ε))^2 ≤ limsup (fun N => coefficientEnergy N f) atTop ∧
    limsup (fun N => coefficientEnergy N f) atTop ≤ (PeriodicNorm f + ε)^2 := by
  have bounds := p122_l52 ⟨f, periodic⟩ positive
  simp only [← periodicNormExtension, ← extendedCoefficientEnergy] at bounds
  exact bounds

theorem p122_l59 (hf : ContinuousPeriodic f) :
    limsup (fun N => coefficientEnergy N f) atTop = PeriodicNorm f ^ 2 := by
  have hl : Tendsto (fun t => (max 0 (PeriodicNorm f - t))^2)
      (𝓝[>] (0:ℝ)) (𝓝 (PeriodicNorm f ^ 2)) := by
    have hc : Continuous (fun t => (max 0 (PeriodicNorm f - t))^2) := by fun_prop
    simpa only [sub_zero,max_eq_right (extendedNormNonneg _)] using
      (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have hu : Tendsto (fun t => (PeriodicNorm f + t)^2)
      (𝓝[>] (0:ℝ)) (𝓝 (PeriodicNorm f ^ 2)) := by
    have hc : Continuous (fun t => (PeriodicNorm f + t)^2) := by fun_prop
    simpa only [add_zero] using
      (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  apply le_antisymm
  · apply ge_of_tendsto hu
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (extendedLimitSuperiorBounds hf hε).2
  · apply le_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (extendedLimitSuperiorBounds hf hε).1

abbrev PlancherelLimitSuperior := @p122_l59

theorem theorem_5_5_4 (hf : ContinuousPeriodic f) :
    HasSum (fun n => ‖FourierTransform f n‖^2) (PeriodicNorm f ^ 2) ∧
    Summable (fun n => |‖FourierTransform f n‖^2|) := by
  have hl := energyHasLimit ⟨f, hf⟩
  simp only [← extendedCoefficientEnergy] at hl
  rw [p122_l59 hf] at hl
  have hs : HasSum (fun n => ‖FourierTransform f n‖^2) (PeriodicNorm f ^ 2) :=
    symmetricNonnegative (fun _ => sq_nonneg _) hl
  exact ⟨hs,by simpa only [abs_of_nonneg (sq_nonneg (_ : ℝ))] using hs.summable⟩

abbrev PlancherelTheorem := @theorem_5_5_4

end

end Tao.Analysis2.Chapter05
