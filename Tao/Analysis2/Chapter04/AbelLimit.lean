import Tao.Analysis2.Chapter04.AbelEstimate
import Tao.Analysis2.Chapter04.FormalPowerSeries

/-! Abel's theorem, the finite part and tail argument (PDF 88–89). -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Filter Topology Tao.Analysis1.Chapter06 Tao.Analysis1.Chapter07

variable {d : ℕ → ℝ} {D ε : ℝ}

theorem p089_l03 (hd : SumsTo d D) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ y ∈ Ico (0:ℝ) 1,
      errorTotal d D y ≤ Prefix (weightedError d D y) (N+1) + ε*y^(N+1) := by
  obtain ⟨N,hN⟩ := (WeakLimitCriterion ..).mp (p087_l81 hd).2.1 _ hε
  refine ⟨N,fun y hy => ?_⟩
  have ht := (DropPrefixLimit _ (N+1) _).mp (p088_l32 hd hy).1
  have ha : |y| < 1 := by rw [abs_of_nonneg hy.1]; exact hy.2
  have hw := proposition_7_2_14_b (p088_l78 ha (N+1)) ε
  have hm (i) : |weightedError d D y (N+1+i)| ≤ ε * weight y (N+1+i) := by
    rw [weightedError,abs_of_nonneg (mul_nonneg (abs_nonneg _) (weightNonneg hy _))]
    apply mul_le_mul_of_nonneg_right _ (weightNonneg hy _)
    simpa using hN (N+1+i+1) (by omega)
  obtain ⟨L,M,hL,_,hl,hm'⟩ := exercise_7_3_1 hm hw
  have hb := (le_abs_self L).trans (hl.trans hm')
  rw [remark_7_2_3 hL ht] at hb
  linarith

abbrev FiniteAbelErrorAndTail := @p089_l03

theorem p089_l11 (d : ℕ → ℝ) (D : ℝ) (N : ℕ) (ε : ℝ) :
    Tendsto (fun y => Prefix (weightedError d D y) (N+1) + ε*y^(N+1))
      (𝓝 (1:ℝ)) (𝓝 ε) := by
  have hc : Continuous (fun y => Prefix (weightedError d D y) (N+1) + ε*y^(N+1)) := by
    unfold Prefix definition_7_2_2_prefix weightedError weight
    fun_prop
  simpa [Prefix,definition_7_2_2_prefix,weightedError,weight] using hc.tendsto 1

abbrev FiniteAbelErrorLimit := p089_l11

theorem p089_l20 (hd : SumsTo d D) :
    Tendsto (errorTotal d D) (𝓝[Ico (0:ℝ) 1] 1) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := p089_l03 hd (half_pos hε)
  have ht := (p089_l11 d D N (ε/2)).eventually (gt_mem_nhds (half_lt_self hε))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds ht] with y hy hb
  have hn := (abs_nonneg _).trans (p088_l32 hd hy).2
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hn]
  exact lt_of_le_of_lt (hN y hy) hb

abbrev AbsoluteAbelErrorTendsToZero := @p089_l20

theorem p089_l20_limsup (hd : SumsTo d D) :
    limsup (errorTotal d D) (𝓝[Ico (0:ℝ) 1] 1) = 0 := by
  haveI := right_nhdsWithin_Ico_neBot (show (0:ℝ) < 1 by norm_num)
  exact (p089_l20 hd).limsup_eq

abbrev AbsoluteAbelErrorUpperLimit := @p089_l20_limsup

theorem p087_l60 (hd : SumsTo d D) :
    Tendsto (PowerSeriesSum 0 d) (𝓝[Ioo (-1:ℝ) 1] 1) (𝓝 D) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hs : Ico (0:ℝ) 1 ∈ 𝓝[Ioo (-1:ℝ) 1] 1 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with y hy hy'
    exact ⟨hy'.le,hy.2⟩
  have ht := (p089_l20 hd).eventually (gt_mem_nhds hε)
  have hsub : 𝓝[Ioo (-1:ℝ) 1] 1 ≤ 𝓝[Ico (0:ℝ) 1] 1 :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hs)
  filter_upwards [hs,ht.filter_mono hsub] with y hy hb
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (p088_l32 hd hy).2 hb

abbrev NormalizedAbelLimit := @p087_l60

end

end Tao.Analysis2.Chapter04
