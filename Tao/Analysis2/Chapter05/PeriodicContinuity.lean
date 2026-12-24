import Tao.Analysis2.Chapter04.PiSeries
import Tao.Analysis2.Chapter05.PeriodicExtension
import Tao.Analysis2.Chapter05.IntegralFrequencies

/-! PDF 109. Continuity at the seam. With a closed fundamental
interval both values already agree by periodicity. With a half-open
one the fractional part gives a discontinuous periodic extension. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Set Filter Topology Chapter04

def p109_l11 (f : ℝ → ℂ) := Periodic 1 f ∧ Continuous f

abbrev ContinuousPeriodic := p109_l11

theorem p109_l14_counterexample {f : ℝ → ℂ} (hf : Periodic 1 f)
    (hc : ContinuousOn f (Icc 0 1)) : Continuous f := by
  have he : (f ∘ fun t => t+1) = f := funext hf.2
  have hn : ContinuousOn f (Icc (-1) 0) := by
    have h := hc.comp (continuous_id.add continuous_const).continuousOn
      (show MapsTo (fun t : ℝ => t+1) (Icc (-1) 0) (Icc 0 1) by
        rintro t ⟨hl,hr⟩
        exact ⟨by linarith,by linarith⟩)
    exact he ▸ h
  have h₀ : ContinuousAt f 0 :=
    ((hn 0 ⟨by norm_num,le_rfl⟩).union (hc 0 ⟨le_rfl,zero_le_one⟩)).continuousAt (by
      rw [Icc_union_Icc_eq_Icc (by norm_num : (-1:ℝ) ≤ 0) zero_le_one]
      exact Icc_mem_nhds (by norm_num) zero_lt_one)
  apply continuous_iff_continuousAt.mpr
  intro x
  have hy : ContinuousAt f (Int.fract x) := by
    rcases (Int.fract_nonneg x).eq_or_lt with h|h
    · rwa [← h]
    · exact hc.continuousAt (Icc_mem_nhds h (Int.fract_lt_one _))
  have ht : ContinuousAt f (x + ((-⌊x⌋ : ℤ):ℝ)) := by
    rw [Int.cast_neg,← sub_eq_add_neg]
    exact hy
  have hu : (f ∘ fun t => t + ((-⌊x⌋ : ℤ):ℝ)) = f := funext (p108_l29 hf _)
  have hv : ContinuousAt (f ∘ fun t => t + ((-⌊x⌋ : ℤ):ℝ)) x :=
    ContinuousAt.comp ht (show ContinuousAt (fun t : ℝ => t + ((-⌊x⌋ : ℤ):ℝ)) x from
    (continuous_id.add continuous_const).continuousAt)
  exact hu ▸ hv

abbrev ClosedPeriodContinuitySuffices := @p109_l14_counterexample

def fractionalWave (x : ℝ) : ℂ := (Int.fract x : ℝ)

theorem p109_l14_corrected :
    Periodic 1 fractionalWave ∧ ContinuousOn fractionalWave (Ico 0 1) ∧
    ¬ContinuousAt fractionalWave 1 := by
  have he : EqOn fractionalWave Complex.ofReal (Ico (0:ℝ) 1) := by
    intro x hx
    rw [fractionalWave,Int.fract_eq_self.mpr hx]
  refine ⟨⟨zero_lt_one,fun x => by rw [fractionalWave,Int.fract_add_one]; rfl⟩,
    Complex.continuous_ofReal.continuousOn.congr he,fun hc => ?_⟩
  have h₁ : Tendsto fractionalWave (𝓝[Ioo (0:ℝ) 1] 1) (𝓝 (1:ℂ)) := by
    have hu := (Complex.continuous_ofReal.tendsto 1).mono_left
      (nhdsWithin_le_nhds (s := Ioo (0:ℝ) 1))
    rw [Complex.ofReal_one] at hu
    apply hu.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (he ⟨hx.1.le,hx.2⟩).symm
  haveI := right_nhdsWithin_Ioo_neBot (show (0:ℝ) < 1 by norm_num)
  have h := tendsto_nhds_unique h₁ (hc.tendsto.mono_left nhdsWithin_le_nhds)
  norm_num [fractionalWave] at h

abbrev HalfOpenPeriodContinuityInsufficient := p109_l14_corrected

theorem p109_l17 (n : ℤ) :
    ContinuousPeriodic (sineWave n) ∧ ContinuousPeriodic (cosineWave n) ∧
    ContinuousPeriodic (harmonic n) := by
  have ha : Continuous (angle n) := continuous_const.mul continuous_id
  have hs := Complex.continuous_ofReal.comp (Real.continuous_sin.comp ha)
  have hc := Complex.continuous_ofReal.comp (Real.continuous_cos.comp ha)
  obtain ⟨hp,hq,hr⟩ := example_5_1_4 n
  refine ⟨⟨hp,hs⟩,⟨hq,hc⟩,hr,?_⟩
  have he : harmonic n = fun x => cosineWave n x + Complex.I * sineWave n x :=
    funext fun x => (theorem_4_7_2_f (angle n x)).1
  rw [he]
  exact hc.add (continuous_const.mul hs)

abbrev ContinuousIntegralFrequencyWaves := p109_l17

theorem p109_l18 (c : ℂ) : ContinuousPeriodic (fun _ => c) :=
  ⟨example_5_1_2_constant zero_lt_one c,continuous_const⟩

abbrev ContinuousPeriodicConstants := p109_l18

theorem p109_l18_square : ¬ContinuousAt squareWave (1/2) ∧ ¬ContinuousPeriodic squareWave := by
  have h : ¬ContinuousAt squareWave (1/2) := by
    intro hc
    haveI := right_nhdsWithin_Ioo_neBot (show (0:ℝ) < 1/2 by norm_num)
    obtain ⟨hl,hr⟩ := example_5_1_4_square.2 0
    rw [Int.cast_zero,zero_add] at hl
    rw [Int.cast_zero,zero_add,zero_add] at hr
    have h₁ : Tendsto squareWave (𝓝[Ioo (0:ℝ) (1/2)] (1/2)) (𝓝 (1:ℂ)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hl x ⟨hx.1.le,hx.2⟩).symm
    have he := tendsto_nhds_unique h₁ (hc.tendsto.mono_left nhdsWithin_le_nhds)
    rw [hr _ ⟨le_rfl,by norm_num⟩] at he
    exact one_ne_zero he
  exact ⟨h,fun hc => h hc.2.continuousAt⟩

abbrev SquareWaveDiscontinuity := p109_l18_square

theorem p109_l19 : ¬ContinuousPeriodic (fun t => Real.sin t) := by
  intro h
  have hs : Real.sin 1 = 0 := by simpa using (Complex.ofReal_injective (h.1.2 0) : Real.sin (0+1) = Real.sin 0)
  exact (p104_l07 (x := 1) ⟨zero_lt_one,by linarith [exercise_4_7_9_bounds.1]⟩).ne' hs

abbrev OrdinarySineNotUnitPeriodic := p109_l19

end

end Tao.Analysis2.Chapter05
