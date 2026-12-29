import Tao.Analysis2.Chapter05.SquareWaveProjection

/-! PDF 115. Approximate the square wave by continuous ramps and
the ramps by Fourier sums. The best approximation inequality for
the square wave then gives inversion in mean square, and taking the
limit of the projection energies gives Plancherel. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Filter Topology Set Tao.Analysis1.Chapter11

theorem wavePolynomialApproximation {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∃ c : ℤ → ℂ, waveError (trigSum M c) < ε := by
  obtain ⟨n,hn⟩ := (rampConvergence.eventually
    (gt_mem_nhds (show 0 < ε/4 by positivity))).exists
  let F := continuousRamps n
  have hf : ContinuousPeriodic (values F) := F.property
  obtain ⟨M,hM⟩ := (((p120_l17 hf).pow 2).eventually
    (gt_mem_nhds (show (0:ℝ)^2 < ε/4 by rw [zero_pow (by decide)]; positivity))).exists
  have h := (compareWaveErrors F (partialFourierMap (values F) M)).2
  rw [meanSquareDistanceExtension] at h
  change waveError (fourierSum M (values F)) ≤
    2 * PeriodicNorm (values F - fourierSum M (values F))^2 + 2 * waveError (values F) at h
  change waveError (values F) < ε/4 at hn
  change PeriodicNorm (values F - fourierSum M (values F))^2 < ε/4 at hM
  exact ⟨M,FourierTransform (values F),h.trans_lt (by linarith)⟩

theorem waveMeanSquareLimit :
    Tendsto (fun N => waveError (fourierSum N squareWave)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨M,c,hc⟩ := wavePolynomialApproximation hε
  filter_upwards [eventually_ge_atTop M] with N hN
  rw [Real.dist_eq,sub_zero,abs_of_pos (waveErrorPositive (partialSumPeriodic N squareWave).2)]
  exact (waveProjectionBest hN c).trans_lt hc

theorem p115_l44_inversion :
    ∃ e : ℕ → ℝ, (∀ N, RI (Icc 0 1) (squaredError (fourierSum N squareWave) squareWave) (e N)) ∧
      Tendsto e atTop (𝓝 0) :=
  ⟨_,fun N => waveErrorIntegral (partialSumPeriodic N squareWave).2,waveMeanSquareLimit⟩

abbrev SquareWaveFourierInversion := p115_l44_inversion

theorem p115_l44_plancherel :
    HasSum (fun n => ‖FourierTransform squareWave n‖^2) (PeriodicNorm squareWave ^ 2) := by
  apply symmetricNonnegative (fun _ => sq_nonneg _)
  have ht := waveMeanSquareLimit.const_sub (1/2)
  simp only [partialWaveError,sub_sub_cancel,sub_zero] at ht
  simp only [fourierSum,corollary_5_3_6_norm] at ht
  rw [squareWaveEnergy]
  exact ht

abbrev SquareWavePlancherel := p115_l44_plancherel

end

end Tao.Analysis2.Chapter05
