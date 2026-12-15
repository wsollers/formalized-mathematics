import Bridger.RealAnalysisConstructive.Chapter08.Poisson

namespace Bridger.RealAnalysisConstructive.Chapter08
noncomputable section
open Real MeasureTheory Filter Topology Set intervalIntegral
variable {r d : ℝ}

theorem p304_l30 : raw (85/100) 0 = 37/3 ∧ raw (75/100) 0 = 7 ∧ raw (50/100) 0 = 3 := by
  norm_num [raw,den]
theorem p304_l40 (p : 0 ≤ r) (q : r < 1) (x : ℝ) :
    P r x ≤ P r 0 ∧ P r 0 = (1+r)/(1-r)/(2*π) := by
  have t := den_pos p q 0
  unfold P raw
  constructor
  · apply div_le_div_of_nonneg_right _ (by positivity)
    apply div_le_div_of_nonneg_left (by nlinarith) t
    simp only [den,cos_zero]; nlinarith [mul_le_mul_of_nonneg_left (cos_le_one x) p]
  congr 1; rw [div_eq_div_iff t.ne' (sub_pos.mpr q).ne']; simp [den]; ring

theorem p304_l41 : Tendsto (fun r => P r 0) (𝓝[<] 1) atTop := by
  apply tendsto_atTop.2
  intro M
  let d := 1/(2*π*(|M|+1))
  have w : 0 < d := by unfold d; positivity
  filter_upwards [Ioo_mem_nhdsLT (show 1-d < 1 by linarith),Ioo_mem_nhdsLT zero_lt_one] with r i j
  rw [(p304_l40 j.1.le j.2 0).2,le_div_iff₀ (by positivity),le_div_iff₀ (sub_pos.mpr j.2)]
  have h : (|M|+1)*(2*π)*d = 1 := by unfold d; field_simp
  calc
    _ ≤ (|M|+1)*(2*π)*(1-r) := by gcongr <;> linarith [le_abs_self M,j.2]
    _ ≤ (|M|+1)*(2*π)*d := by gcongr; linarith [i.1]
    _ ≤ _ := by linarith [j.1]

theorem lemma_8_3_8_1 (p : 0 ≤ r) (q : r < 1) (x : ℝ) : 0 ≤ P r x :=
  div_nonneg (div_nonneg (by nlinarith) (den_pos p q x).le) (by positivity)

lemma oneCoeff (k : ℤ) : coeff (liftR (fun _ => 1)) k = if k = 0 then 1 else 0 := by
  simp only [coeff,liftR,Complex.ofReal_one,one_mul,lemma_8_2_9,neg_eq_zero]
  split <;> simp [pi_ne_zero]

theorem lemma_8_3_8_2_corrected (p : 0 ≤ r) (q : r < 1) : (∫ t in -π..π, P r t) = 1 := by
  have t := corollary_8_3_7 (f := fun _ => 1) intervalIntegrable_const (fun _ => rfl) p q 0
  unfold radial at t
  rw [tsum_eq_single 0] at t
  · have e := congrArg Complex.re t
    simpa [mode,oneCoeff,conv,definition_8_3_5,eq_comm] using e
  rintro (_|n) h
  · contradiction
  simp only [mode, oneCoeff, if_neg (show (n:ℤ)+1 ≠ 0 by omega),
    if_neg (show -((n:ℤ)+1) ≠ 0 by omega), zero_mul, zero_add]

theorem lemma_8_3_8_2_counterexample : (1/(2*π))*(∫ t in -π..π, P 0 t) ≠ 1 := by
  rw [lemma_8_3_8_2_corrected le_rfl zero_lt_one,mul_one]
  intro e; linarith [(div_eq_iff (by positivity : 2*π ≠ 0)).mp e,pi_gt_three]

theorem lemma_8_3_8_3_counterexample :
    0 < 3*π ∧ ¬ Tendsto (fun r => ∫ x in 3*π..π, P r x) (𝓝[<] 1) (𝓝 0) := by
  refine ⟨by positivity,fun h => ?_⟩
  have k : Tendsto (fun r => ∫ x in 3*π..π, P r x) (𝓝[<] 1) (𝓝 (-1)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r i
    have e := (kernelPeriodic r).intervalIntegral_add_eq π (-π)
    rw [show π+2*π = 3*π by ring,show -π+2*π = π by ring,lemma_8_3_8_2_corrected i.1.le i.2] at e
    rw [integral_symm,e]
  exact neg_ne_zero.mpr one_ne_zero (tendsto_nhds_unique k h)

theorem p305_l18 (p : 1/2 ≤ r) (q : r < 1) (u : 0 < d) (v : d ≤ π) :
    (∫ x in d..π, P r x) ≤ (π-d)*((1-r^2)/(1-cos d)/(2*π)) := by
  have k : 0 ≤ r := by linarith
  have c : 0 < 1-cos d := sub_pos.mpr (by
    simpa using cos_lt_cos_of_nonneg_of_le_pi (show (0:ℝ) ≤ 0 from le_rfl) v u)
  rw [← smul_eq_mul,← intervalIntegral.integral_const]
  apply integral_mono_on v ((kernelCont k q).intervalIntegrable ..) intervalIntegrable_const
  intro x i
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply div_le_div_of_nonneg_left (by nlinarith) c
  unfold den
  nlinarith [sq_nonneg (1-r),mul_nonneg (show 0 ≤ 2*r-1 by linarith)
    (sub_nonneg.mpr (cos_le_one x)),cos_le_cos_of_nonneg_of_le_pi u.le i.2 i.1]

theorem lemma_8_3_8_3_corrected (u : 0 < d) (v : d ≤ π) :
    Tendsto (fun r => ∫ x in d..π, P r x) (𝓝[<] 1) (𝓝 0) := by
  have t : Tendsto (fun r : ℝ => (π-d)*((1-r^2)/(1-cos d)/(2*π))) (𝓝[<] 1) (𝓝 0) := by
    have h : Continuous (fun r : ℝ => (π-d)*((1-r^2)/(1-cos d)/(2*π))) := by fun_prop
    simpa using (h.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r i
    exact integral_nonneg_of_forall v (lemma_8_3_8_1 i.1.le i.2)
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1:ℝ)/2 < 1)] with r i
  exact p305_l18 i.1.le i.2 u v

theorem p305_l21 (k : ℤ) :
    (∫ t in -π..π, E k t)/(2*π:ℂ) = if k = 0 then 1 else 0 := by
  rw [lemma_8_2_9]; split <;> simp [pi_ne_zero]

abbrev KernelPlotScale := @p304_l30
abbrev KernelPeak := @p304_l40
abbrev PositivePoisson := @lemma_8_3_8_1
abbrev ProbabilityKernel := @lemma_8_3_8_2_corrected
abbrev DoubleNormalization := @lemma_8_3_8_2_counterexample
abbrev TailOutsidePeriod := @lemma_8_3_8_3_counterexample
abbrev OffCenterEstimate := @p305_l18
abbrev ConcentrationOnPeriod := @lemma_8_3_8_3_corrected
abbrev NormalizedCharacters := @p305_l21

abbrev PeakEscape := @p304_l41

end
end Bridger.RealAnalysisConstructive.Chapter08
