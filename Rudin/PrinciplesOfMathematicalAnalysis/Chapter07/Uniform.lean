import Rudin.PrinciplesOfMathematicalAnalysis.Chapter07.Pointwise
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
open Filter Topology Set
noncomputable section
variable {X Y : Type*} {s : Set X} {a b x : ℝ}

open scoped ENNReal
section
variable [MetricSpace Y] {u : ℕ → X → Y} {f : X → Y}

theorem definition_7_7 :
    TendstoUniformlyOn u f atTop s ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ s, dist (u n x) (f x) ≤ ε := by
  rw [Metric.tendstoUniformlyOn_iff]
  constructor
  · intro H ε h
    obtain ⟨N,T⟩ := eventually_atTop.1 (H ε h)
    exact ⟨N,fun n hn x hx => (dist_comm _ _).trans_le (T n hn x hx).le⟩
  intro H ε h
  obtain ⟨N,T⟩ := H _ (half_pos h)
  exact eventually_atTop.2 ⟨N,fun n hn x hx => by
    rw [dist_comm]; exact (T n hn x hx).trans_lt (half_lt_self h)⟩
noncomputable abbrev UniformLimit := @definition_7_7

theorem definition_7_7_pointwise (T : TendstoUniformlyOn u f atTop s) :
    PointwiseLimit u f s := fun _ hx => T.tendsto_at hx
noncomputable abbrev UniformImpliesPointwise := @definition_7_7_pointwise

theorem theorem_7_8 [CompleteSpace Y] :
    (∃ f, TendstoUniformlyOn u f atTop s) ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ x ∈ s, dist (u n x) (u m x) ≤ ε := by
  constructor
  · rintro ⟨f,T⟩ ε he
    obtain ⟨N,R⟩ := definition_7_7.mp T _ (half_pos he)
    refine ⟨N,fun n hn m hm x hx => ?_⟩
    linarith [dist_triangle_right (u n x) (u m x) (f x),R n hn x hx,R m hm x hx]
  intro H
  have C (x) (hx : x ∈ s) : CauchySeq (fun n => u n x) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨N,R⟩ := H _ (half_pos he)
    exact ⟨N,fun n hn m hm => (R n hn m hm x hx).trans_lt (half_lt_self he)⟩
  classical
  by_cases h : Nonempty Y
  case neg => exact ⟨u 0,Metric.tendstoUniformlyOn_iff.mpr fun _ _ => Eventually.of_forall fun _ x _ => (h ⟨u 0 x⟩).elim⟩
  let f := fun x => limUnder atTop (fun n => u n x)
  have L (x) (hx : x ∈ s) : Tendsto (fun n => u n x) atTop (𝓝 (f x)) :=
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (C x hx))
  refine ⟨f,definition_7_7.mpr fun ε he => ?_⟩
  obtain ⟨N,R⟩ := H ε he
  exact ⟨N,fun n hn x hx => le_of_tendsto (tendsto_const_nhds.dist (L x hx))
    (eventually_atTop.mpr ⟨N,fun m hm => R n hn m hm x hx⟩)⟩
noncomputable abbrev UniformCauchyCriterion := @theorem_7_8

theorem theorem_7_9 :
    TendstoUniformlyOn u f atTop s ↔
    Tendsto (fun n => ⨆ x ∈ s, edist (f x) (u n x)) atTop (𝓝 0) := by
  rw [EMetric.tendstoUniformlyOn_iff,tendsto_order]
  constructor
  · intro H
    refine ⟨fun a ha => (not_lt_of_ge bot_le ha).elim,fun ε he => ?_⟩
    obtain ⟨δ,hδ,h⟩ := exists_between he
    filter_upwards [H δ hδ] with n hn
    exact lt_of_le_of_lt (iSup_le fun x => iSup_le fun hx => (hn x hx).le) h
  rintro ⟨_,H⟩ ε he
  filter_upwards [H ε he] with n hn x hx
  exact lt_of_le_of_lt (le_iSup₂_of_le x hx le_rfl) hn
noncomputable abbrev SupremumCriterion := @theorem_7_9

end

def definition_7_7_series [NormedAddCommGroup Y] (u : ℕ → X → Y) (f : X → Y) (s : Set X) :=
  TendstoUniformlyOn (fun n x => ∑ i ∈ Finset.range n, u i x) f atTop s
noncomputable abbrev UniformSeries := @definition_7_7_series

theorem theorem_7_10 [NormedAddCommGroup Y] [CompleteSpace Y] {u : ℕ → X → Y}
    {M : ℕ → ℝ} (S : Summable M) (B : ∀ n x, x ∈ s → ‖u n x‖ ≤ M n) :
    UniformSeries u (fun x => ∑' n, u n x) s :=
  tendstoUniformlyOn_tsum_nat S B
noncomputable abbrev WeierstrassMajorant := @theorem_7_10

theorem majorant_converse :
    ∃ (u : ℕ → Unit → ℝ) (f : Unit → ℝ), UniformSeries u f univ ∧
      ¬∃ M : ℕ → ℝ, Summable M ∧ ∀ n x, ‖u n x‖ ≤ M n := by
  let v := fun n : ℕ => 1/((n:ℝ)+1)
  have H : Antitone v := fun i j h => one_div_le_one_div_of_le (by positivity) (by gcongr)
  have T : Tendsto v atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (tendsto_atTop_mono (fun n => (lt_add_one _).le) tendsto_natCast_atTop_atTop)
  obtain ⟨l,L⟩ := H.tendsto_alternating_series_of_tendsto_zero T
  refine ⟨fun n _ => (-1)^n*v n,fun _ => l,Metric.tendstoUniformlyOn_iff.mpr ?_,?_⟩
  · intro ε he
    filter_upwards [Metric.tendsto_nhds.mp L ε he] with n hn x _
    rwa [dist_comm]
  rintro ⟨M,S,B⟩
  have V : Summable v := Summable.of_nonneg_of_le (fun n => by unfold v; positivity)
    (fun n => by simpa [v,norm_mul,abs_of_pos (by positivity : 0 < (n:ℝ)+1)] using B n ()) S
  exact (not_tendsto_nhds_of_tendsto_atTop Real.tendsto_sum_range_one_div_nat_succ_atTop)
    _ V.hasSum.tendsto_sum_nat
noncomputable abbrev MajorantConverseFails := @majorant_converse

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
