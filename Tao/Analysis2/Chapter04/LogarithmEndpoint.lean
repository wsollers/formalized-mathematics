import Tao.Analysis2.Chapter04.LogarithmPowerSeries

/-! Example 4.5.7, Exercise 4.5.6 (PDF 94–95). Use Abel's theorem
after the alternating test, then translate and scale the expansion at one. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Filter Topology

theorem example_4_5_7 :
    NumericalSeriesSumsTo (fun n : ℕ => (-1 : ℝ)^n / ((n : ℝ) + 1)) (seriesLog 2) := by
  obtain ⟨L, converges⟩ := p094_l23
  have positive : (0 : ℝ) < 2 := by norm_num
  haveI := right_nhdsWithin_Ioo_neBot positive
  have value : L = seriesLog 2 := tendsto_nhds_unique (p094_l28 converges)
    ((p093_l35.1.continuousAt (Ioi_mem_nhds positive)).continuousWithinAt (s := Ioo 0 2))
  rw [← value]
  have constant : logCoefficients 0 = 0 := by simp [logCoefficients]
  have coefficient (n : ℕ) : logCoefficients (n+1) = (-1 : ℝ)^n / ((n : ℝ)+1) := by
    simp [logCoefficients, pow_succ]
  apply (converges.comp (tendsto_add_atTop_nat 1)).congr'
  filter_upwards with n
  simp only [Function.comp_apply, Finset.sum_range_succ', coefficient, constant, add_zero]

abbrev AlternatingHarmonicByAbel := example_4_5_7

theorem exercise_4_5_6 : RealAnalyticOn (Ioi 0) seriesLog := by
  refine ⟨isOpen_Ioi,fun a ha => ?_⟩
  change 0 < a at ha
  have hs : centered a a ⊆ Ioi 0 := fun x hx => by
    change 0 < x
    linarith [hx.1]
  have hc : Expansion (Ioi 0) (fun _ => seriesLog a) a a (truncated 0 (fun _ => seriesLog a)) :=
    finiteExpansion ha hs 0 (fun _ _ => by simp)
  have hd : Expansion (Ioi 0) (fun x => seriesLog (x/a)) a a
      (fun n => logCoefficients n/a^n) := by
    refine expansionOfSums ha hs (fun x hx => ?_)
    have hx' : x/a ∈ Ioo (0:ℝ) 2 :=
      ⟨div_pos (hs hx) ha,(div_lt_iff₀ ha).mpr (by linarith [hx.2])⟩
    have he : terms a (fun n => logCoefficients n/a^n) x = terms 1 logCoefficients (x/a) := by
      funext n
      unfold terms PowerTerm definition_4_1_1
      rw [show x/a-1=(x-a)/a by field_simp,div_pow]
      ring
    rw [he]
    exact theorem_4_5_6_e_series hx'
  obtain ⟨_,_,hr,h⟩ := hc.add hd
  refine ⟨a,_,ha,hs,hr,fun x hx => ?_⟩
  have ht := h x hx
  dsimp only at ht
  rwa [← theorem_4_5_6_b ha (div_pos (hs hx) ha),mul_div_cancel₀ _ ha.ne'] at ht

abbrev LogarithmAnalyticPositive := exercise_4_5_6

end

end Tao.Analysis2.Chapter04
