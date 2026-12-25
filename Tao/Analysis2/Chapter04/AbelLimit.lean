import Tao.Analysis2.Chapter04.AbelEstimate

/-! Abel's theorem (PDF 87–89). At the normalized right endpoint
the series may converge conditionally. Keep its original order. -/

namespace Tao.Analysis2.Chapter04

open Set Filter Topology

variable {d : ℕ → ℝ} {D : ℝ}

theorem p087_l60 (hd : NumericalSeriesSumsTo d D) :
    Tendsto (PowerSeriesSum 0 d) (𝓝[Ioo (-1:ℝ) 1] 1) (𝓝 D) := by
  -- Near one the points of (-1,1) already belong to [0,1).
  have near : Ico (0:ℝ) 1 ∈ 𝓝[Ioo (-1:ℝ) 1] 1 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))]
      with y inside positive
    exact ⟨positive.le, inside.2⟩
  have restrict : 𝓝[Ioo (-1:ℝ) 1] 1 ≤ 𝓝[Ico (0:ℝ) 1] 1 :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr near)
  -- Squeeze the distance to D between zero and the weighted error.
  have error := (p089_l20 hd).mono_left restrict
  apply Metric.tendsto_nhds.mpr
  intro ε positive
  filter_upwards [near, error.eventually (gt_mem_nhds positive)] with y inside small
  rw [Real.dist_eq]
  exact (p088_l32 hd inside).2.trans_lt small

abbrev NormalizedAbelLimit := @p087_l60

end Tao.Analysis2.Chapter04
