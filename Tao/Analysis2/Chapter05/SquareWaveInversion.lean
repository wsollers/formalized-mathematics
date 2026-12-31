import Tao.Analysis2.Chapter05.SquareWaveProjection

/-! PDF 115. Approximate the square wave by continuous ramps and
the ramps by Fourier sums. The best approximation inequality for
the square wave then gives inversion in mean square. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Filter Topology Set Chapter03

theorem wavePolynomialApproximation {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∃ c : ℤ → ℂ, waveError (trigSum M c) < ε := by
  obtain ⟨n, smallRampError⟩ := (rampConvergence.eventually
    (gt_mem_nhds (show 0 < ε/4 by positivity))).exists
  let F := continuousRamps n
  let ramp : ContinuousPeriodicFunction := ⟨values F, F.property⟩
  obtain ⟨M, smallProjectionError⟩ := (((p120_l17 ramp).pow 2).eventually
    (gt_mem_nhds (show (0:ℝ)^2 < ε/4 by rw [zero_pow (by decide)]; positivity))).exists
  have combined := (compareWaveErrors F (continuousPartialFourierMap ramp M)).2
  change waveError (continuousFourierSum M ramp) ≤
    2 * ContinuousPeriodicNorm (projectionResidual M ramp)^2 + 2 * waveError (values F) at combined
  change waveError (values F) < ε/4 at smallRampError
  change ContinuousPeriodicNorm (projectionResidual M ramp)^2 < ε/4 at smallProjectionError
  exact ⟨M, ContinuousFourierTransform ramp, combined.trans_lt (by linarith)⟩

theorem waveMeanSquareLimit :
    Tendsto (fun N => waveError (trigSum N waveCoefficient)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨M, c, close⟩ := wavePolynomialApproximation hε
  filter_upwards [eventually_ge_atTop M] with N included
  rw [Real.dist_eq,sub_zero,abs_of_pos (waveErrorPositive (periodicTrigSum N waveCoefficient).2)]
  exact (waveProjectionBest included c).trans_lt close

theorem p115_l44_inversion :
    ∃ e : ℕ → ℝ, (∀ N, RiemannArea (squaredError (trigSum N waveCoefficient) squareWave) 0 1 (e N)) ∧
      Tendsto e atTop (𝓝 0) :=
  ⟨_, fun N => waveErrorIntegral (periodicTrigSum N waveCoefficient).2, waveMeanSquareLimit⟩

abbrev SquareWaveFourierInversion := p115_l44_inversion

end

end Tao.Analysis2.Chapter05
