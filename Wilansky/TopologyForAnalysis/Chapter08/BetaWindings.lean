import Wilansky.TopologyForAnalysis.Chapter08.Beta
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Pointwise

def ternaryWinding (x : ℝ) : C(Beta ℕ,UnitAddCircle) :=
  extendCompact ⟨fun n : ℕ => ↑((3 : ℝ)^n * x),continuous_of_discreteTopology⟩

private def halfStep (n : ℕ) : ℝ := (1/2) / 3^n

-- Once a step winds halfway round the circle, tripling preserves that
-- half-turn. Thus every tail cluster in βℕ detects the same difference.
private lemma halfTurn (n m : ℕ) (later : n ≤ m) :
    (↑((3 : ℝ)^m * halfStep n) : UnitAddCircle) = ↑((1 : ℝ)/2) := by
  induction m, later using Nat.le_induction with
  | base =>
    unfold halfStep
    rw [mul_div_cancel₀ _ (by positivity : (3 : ℝ)^n ≠ 0)]
  | succ m _ ih =>
    let a := (3 : ℝ)^m * halfStep n
    have triple : (3 : ℝ)^(m+1) * halfStep n = a + a + a := by
      unfold a
      rw [pow_succ]
      ring
    change (↑a : UnitAddCircle) = ↑((1 : ℝ)/2) at ih
    rw [triple,AddCircle.coe_add,AddCircle.coe_add,ih,← AddCircle.coe_add,← AddCircle.coe_add,
      show (1 : ℝ)/2 + 1/2 + 1/2 = 1/2 + 1 by norm_num,AddCircle.coe_add_period]

private lemma halfTurnAtCluster {z : Beta ℕ} (cluster : MapClusterPt z atTop (eta (X := ℕ)))
    {x y : ℝ} {n : ℕ} (difference : x - y = halfStep n) :
    dist (ternaryWinding x z) (ternaryWinding y z) = 1/2 := by
  have closed : IsClosed {w | dist (ternaryWinding x w) (ternaryWinding y w) = 1/2} :=
    isClosed_eq ((ternaryWinding x).continuous.dist (ternaryWinding y).continuous) continuous_const
  apply closed.mem_of_mapClusterPt cluster
  filter_upwards [eventually_ge_atTop n] with m later
  change dist (ternaryWinding x (eta m)) (ternaryWinding y (eta m)) = 1/2
  unfold ternaryWinding
  rw [extendCompact_eta,extendCompact_eta]
  change dist (↑((3 : ℝ)^m * x) : UnitAddCircle) ↑((3 : ℝ)^m * y) = 1/2
  rw [dist_eq_norm,← AddCircle.coe_sub,← mul_sub,difference,halfTurn n m later,
    AddCircle.norm_half_period_eq,abs_one]

theorem p169_l04 :
    ∃ z : Beta ℕ, MapClusterPt z atTop (eta (X := ℕ)) ∧ ∃ c : UnitAddCircle,
      ¬ NullMeasurableSet {x : ℝ | dist (ternaryWinding x z) c < 1/8} volume := by
  obtain ⟨z,hz⟩ := exists_clusterPt_of_compactSpace (Filter.map (eta (X := ℕ)) atTop)
  have cluster : MapClusterPt z atTop (eta (X := ℕ)) := hz
  let centers := denseSeq UnitAddCircle
  let A (k : ℕ) := {x : ℝ | dist (ternaryWinding x z) (centers k) < 1/8}
  have full : (⋃ k, A k) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨k,hit⟩ := (denseRange_denseSeq UnitAddCircle).exists_mem_open
      (Metric.isOpen_ball (x := ternaryWinding x z) (ε := 1/8))
      ⟨_,Metric.mem_ball_self (by norm_num)⟩
    exact mem_iUnion.mpr ⟨k,by
      change dist (ternaryWinding x z) (centers k) < 1/8
      rw [dist_comm]
      exact hit⟩
  obtain ⟨k,positive⟩ : ∃ k, 0 < volume (A k) := by
    apply exists_measure_pos_of_not_measure_iUnion_null
    rw [full,Real.volume_univ]
    exact ENNReal.top_ne_zero
  refine ⟨z,cluster,centers k,fun measurable => ?_⟩
  obtain ⟨core,subset,borel,agrees⟩ := measurable.exists_measurable_subset_ae_eq
  have corePositive : 0 < volume core := by rw [measure_congr agrees]; exact positive
  have near : core - core ∈ 𝓝 (0 : ℝ) :=
    Measure.sub_mem_nhds_zero_of_addHaar_pos volume core borel corePositive
  have small : Tendsto halfStep atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1/2 : ℝ))).div_atTop (tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1 : ℝ) < 3))
  obtain ⟨n,hit⟩ := (small.eventually (eventually_mem_set.mpr near)).exists
  obtain ⟨x,hx,y,hy,difference⟩ := Set.mem_sub.mp hit
  have left : dist (ternaryWinding x z) (centers k) < 1/8 := subset hx
  have right : dist (ternaryWinding y z) (centers k) < 1/8 := subset hy
  have bound := dist_triangle (ternaryWinding x z) (centers k) (ternaryWinding y z)
  rw [halfTurnAtCluster cluster difference,dist_comm (centers k)] at bound
  linarith
abbrev NonmeasurableRealSetFromBetaNaturals := p169_l04

end Wilansky.TopologyForAnalysis.Chapter08
