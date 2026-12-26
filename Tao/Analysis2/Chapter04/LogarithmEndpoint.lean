import Tao.Analysis2.Chapter04.LogarithmPowerSeries
import Tao.Analysis2.Chapter04.AbelTheorem
import Tao.Analysis1.Chapter07.Alternating

/-! Example 4.5.7, Exercise 4.5.6 (PDF 94–95). Use Abel's theorem
after the alternating test, then translate and scale the expansion at one. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Filter Topology Tao.Analysis1.Chapter06 Tao.Analysis1.Chapter07

theorem p094_l23 : SeriesConverges logCoefficients := by
  obtain ⟨p,d,h⟩ := example_7_2_13_terms
  have hc := (proposition_7_2_12 0 p (fun i => d (Nat.le_succ i))).mpr h
  have he : (fun n => logCoefficients (1+n)) = signed 0 unitFrac := by
    funext n
    simp [logCoefficients,signed,unitFrac,Nat.add_comm 1 n,pow_succ,div_eq_mul_inv]
  apply (convergenceAfterConstant logCoefficients).mp
  rw [he]
  exact hc

abbrev AlternatingLogConverges := p094_l23

theorem p094_l28 {L : ℝ} (h : SumsTo logCoefficients L) :
    Tendsto seriesLog (𝓝[Ioo (0:ℝ) 2] 2) (𝓝 L) := by
  have hc : SumsTo (fun n => logCoefficients n * (1:ℝ)^n) L := by simpa using h
  have ht := theorem_4_3_1_right (a := 1) zero_lt_one hc
  rw [show centered 1 1 = Ioo (0:ℝ) 2 by norm_num [centered],show (1:ℝ)+1=2 by norm_num] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact sumOfConvergentTerms (theorem_4_5_6_e_series hx)

abbrev AlternatingAbelLimit := @p094_l28

theorem example_4_5_7 : SumsTo (fun n : ℕ => (-1:ℝ)^n / ((n:ℝ)+1)) (seriesLog 2) := by
  obtain ⟨L,hL⟩ := p094_l23
  haveI := right_nhdsWithin_Ioo_neBot (show (0:ℝ) < 2 by norm_num)
  have he := tendsto_nhds_unique (p094_l28 hL)
    ((p093_l35.1.continuousAt (Ioi_mem_nhds (show (0:ℝ) < 2 by norm_num))).continuousWithinAt
      (s := Ioo 0 2))
  have hs := (DropPrefixLimit _ 1 _).mp hL
  rw [he] at hs
  simpa [Prefix,definition_7_2_2_prefix,logCoefficients,Nat.add_comm 1,pow_succ] using hs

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
