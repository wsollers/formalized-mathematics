import Tao.Analysis2.Chapter05.AbsoluteFourierSeries

/-! Theorem 5.5.4 (PDF 121–122). Use the triangle inequality and
finite Plancherel, then squeeze the limiting energy. On PDF 122 the
lower bound must first be truncated at zero before squaring. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Filter Topology

variable {f g : ℝ → ℂ} {ε : ℝ}

theorem reversePeriodicTriangle (hf : ContinuousPeriodic f) (hg : ContinuousPeriodic g) :
    PeriodicNorm f - PeriodicNorm (f-g) ≤ PeriodicNorm g ∧
    PeriodicNorm g ≤ PeriodicNorm f + PeriodicNorm (f-g) := by
  have hl := extendedTriangle (subPeriodic hf hg) hg
  rw [sub_add_cancel] at hl
  have hr := extendedTriangle (subPeriodic hg hf) hf
  rw [sub_add_cancel] at hr
  have he : PeriodicNorm (g-f) = PeriodicNorm (f-g) := by
    have symmetry := exercise_5_2_4.symm (asPeriodic hg) (asPeriodic hf)
    rw [meanSquareDistanceExtension, meanSquareDistanceExtension] at symmetry
    exact symmetry
  rw [he] at hr
  exact ⟨by linarith,by linarith⟩

theorem p122_l20 (hf : ContinuousPeriodic f) (hε : 0 < ε) :
    ∀ᶠ N in atTop, PeriodicNorm f - ε ≤ PeriodicNorm (fourierSum N f) ∧
      PeriodicNorm (fourierSum N f) ≤ PeriodicNorm f + ε := by
  filter_upwards [(extendedFourierResidualLimit hf).eventually (gt_mem_nhds hε)] with N hN
  obtain ⟨hl,hr⟩ := reversePeriodicTriangle hf (partialSumPeriodic N f)
  constructor <;> linarith

abbrev FourierNormSqueeze := @p122_l20

theorem p122_l31 (f : ℝ → ℂ) (N : ℕ) :
    PeriodicNorm (fourierSum N f) = Real.sqrt (coefficientEnergy N f) := by
  rw [← show PeriodicNorm (fourierSum N f)^2 = coefficientEnergy N f from
    extendedTrigNormSquared N (FourierTransform f),Real.sqrt_sq (extendedNormNonneg _)]

abbrev PartialFourierNorm := p122_l31

theorem p122_l47_counterexample :
    ContinuousPeriodic (0:ℝ → ℂ) ∧
    (∀ N, coefficientEnergy N 0 < (PeriodicNorm 0 - 1)^2) ∧
    limsup (fun N => coefficientEnergy N 0) atTop < (PeriodicNorm 0 - 1)^2 := by
  have hz : ContinuousPeriodic (0:ℝ → ℂ) := p109_l18 0
  have he (n : ℤ) : FourierTransform 0 n = 0 := by
    rw [FourierTransform,periodicInnerBridge hz.2 (p113_l29 n).2]
    simp
  have ht (N : ℕ) : coefficientEnergy N 0 = 0 := by simp [coefficientEnergy,he]
  have hl : limsup (fun N => coefficientEnergy N 0) atTop = 0 :=
    (show Tendsto (fun N => coefficientEnergy N 0) atTop (𝓝 0) by
      simp_rw [ht]; exact tendsto_const_nhds).limsup_eq
  refine ⟨hz,fun N => ?_,?_⟩
  · rw [ht,(extendedNormDefinite hz).mpr rfl]
    norm_num
  · rw [hl,(extendedNormDefinite hz).mpr rfl]
    norm_num

abbrev SquaredLowerBoundFailsAtZero := p122_l47_counterexample

theorem p122_l47_corrected (hf : ContinuousPeriodic f) (hε : 0 < ε) :
    ∀ᶠ N in atTop, (max 0 (PeriodicNorm f - ε))^2 ≤ coefficientEnergy N f ∧
      coefficientEnergy N f ≤ (PeriodicNorm f + ε)^2 := by
  filter_upwards [p122_l20 hf hε] with N hN
  rw [← show PeriodicNorm (fourierSum N f)^2 = coefficientEnergy N f from
    extendedTrigNormSquared N (FourierTransform f)]
  exact ⟨pow_le_pow_left₀ (le_max_left ..) (max_le (extendedNormNonneg _) hN.1) 2,
    pow_le_pow_left₀ (extendedNormNonneg _) hN.2 2⟩

abbrev TruncatedEnergyBounds := @p122_l47_corrected

theorem energyHasLimit (hf : ContinuousPeriodic f) :
    Tendsto (fun N => coefficientEnergy N f) atTop
      (𝓝 (limsup (fun N => coefficientEnergy N f) atTop)) := by
  have hm : Monotone (fun N => coefficientEnergy N f) := by
    intro m n h
    exact Finset.sum_le_sum_of_subset_of_nonneg (bandMonotone h) (fun _ _ _ => sq_nonneg _)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (p122_l47_corrected hf zero_lt_one)
  have hb : BddAbove (Set.range fun n => coefficientEnergy n f) := by
    refine ⟨(PeriodicNorm f + 1)^2,?_⟩
    rintro _ ⟨n,rfl⟩
    exact (hm (le_max_left n N)).trans (hN _ (le_max_right n N)).2
  have ht := tendsto_atTop_ciSup hm hb
  rw [ht.limsup_eq]
  exact ht

theorem p122_l52 (hf : ContinuousPeriodic f) (hε : 0 < ε) :
    (max 0 (PeriodicNorm f - ε))^2 ≤ limsup (fun N => coefficientEnergy N f) atTop ∧
    limsup (fun N => coefficientEnergy N f) atTop ≤ (PeriodicNorm f + ε)^2 :=
  ⟨ge_of_tendsto (energyHasLimit hf) ((p122_l47_corrected hf hε).mono fun _ h => h.1),
    le_of_tendsto (energyHasLimit hf) ((p122_l47_corrected hf hε).mono fun _ h => h.2)⟩

abbrev LimitSuperiorEnergyBounds := @p122_l52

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
    exact (p122_l52 hf hε).2
  · apply le_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (p122_l52 hf hε).1

abbrev PlancherelLimitSuperior := @p122_l59

theorem theorem_5_5_4 (hf : ContinuousPeriodic f) :
    HasSum (fun n => ‖FourierTransform f n‖^2) (PeriodicNorm f ^ 2) ∧
    Summable (fun n => |‖FourierTransform f n‖^2|) := by
  have hl := energyHasLimit hf
  rw [p122_l59 hf] at hl
  have hs : HasSum (fun n => ‖FourierTransform f n‖^2) (PeriodicNorm f ^ 2) :=
    symmetricNonnegative (fun _ => sq_nonneg _) hl
  exact ⟨hs,by simpa only [abs_of_nonneg (sq_nonneg (_ : ℝ))] using hs.summable⟩

abbrev PlancherelTheorem := @theorem_5_5_4

end

end Tao.Analysis2.Chapter05
