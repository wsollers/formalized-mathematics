import Wilansky.TopologyForAnalysis.Chapter12.Lengths
import Mathlib.Topology.UnitInterval

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Topology Filter Chapter02

abbrev p259_l40 := unitInterval ≃ₜ unitInterval
abbrev IntervalGroup := p259_l40 -- 259:39-45 =Homeomorph

def asMap (f : IntervalGroup) : C(unitInterval, unitInterval) := ⟨f,f.continuous⟩
def p259_l46 (f : IntervalGroup) := dist (asMap f) (asMap 1)
abbrev Displacement := p259_l46 -- 259:46

theorem p259_l46_max (f : IntervalGroup) : IsGreatest
    (Set.range fun x => dist (f x) x) (Displacement f) := by
  refine ⟨?_,?_⟩
  · by_contra missing
    have strict : Displacement f < Displacement f := by
      apply ContinuousMap.dist_lt_of_nonempty
      intro x
      exact lt_of_le_of_ne (ContinuousMap.dist_apply_le_dist x) (fun eq => missing ⟨x,eq⟩)
    exact lt_irrefl _ strict
  rintro _ ⟨x,rfl⟩
  exact ContinuousMap.dist_apply_le_dist (f := asMap f) (g := asMap 1) x
abbrev MaximumDisplacementAttained := p259_l46_max -- 259:46-50 ContinuousMap.dist_apply_le_dist

theorem p259_l49 (f : IntervalGroup) : Displacement f⁻¹ = Displacement f := by
  have bound (g : IntervalGroup) : Displacement g⁻¹ ≤ Displacement g := by
    obtain ⟨x,maximum⟩ := (p259_l46_max g⁻¹).1
    change dist (g⁻¹ x) x = Displacement g⁻¹ at maximum
    rw [← maximum,dist_comm]
    simpa using (p259_l46_max g).2 (Set.mem_range_self (g⁻¹ x))
  exact le_antisymm (bound f) (by simpa using bound f⁻¹)
abbrev InverseDisplacement := p259_l49 -- 259:49-52

theorem p259_l52 (f g : IntervalGroup) : Displacement (f*g) ≤ Displacement f + Displacement g := by
  obtain ⟨x,maximum⟩ := (p259_l46_max (f*g)).1
  rw [← maximum]
  exact (dist_triangle (f (g x)) (g x) x).trans
    (add_le_add ((p259_l46_max f).2 (Set.mem_range_self (g x)))
      ((p259_l46_max g).2 (Set.mem_range_self x)))
abbrev DisplacementSubadditive := p259_l52 -- 259:52-55

theorem example_12_1_3 : AbsoluteValueFunction Displacement := by
  refine ⟨⟨fun _ => dist_nonneg,dist_self _,p259_l49,p259_l52⟩,fun g u limit => ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε positive
  obtain ⟨δ,small,control⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous g.continuous) ε positive
  filter_upwards [limit.eventually (gt_mem_nhds small)] with n bound
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ Displacement _ from dist_nonneg)]
  obtain ⟨x,maximum⟩ := (p259_l46_max (g*u n*g⁻¹)).1
  rw [← maximum]
  have close := control ((show dist (u n (g⁻¹ x)) (g⁻¹ x) ≤ Displacement (u n) from
    (p259_l46_max (u n)).2 (Set.mem_range_self (g⁻¹ x))).trans_lt bound)
  simpa using close
abbrev IntervalDisplacementIsLength := example_12_1_3 -- 259:47-260:8

theorem p260_l09 (f : IntervalGroup) (nonidentity : f ≠ 1) : 0 < Displacement f := by
  apply dist_pos.mpr
  exact fun same => nonidentity (Homeomorph.ext fun x => DFunLike.congr_fun same x)
abbrev PositiveNonidentityDisplacement := p260_l09 -- 260:8-9

theorem p260_l10 (f g : IntervalGroup) :
    RightDistance Displacement f g = dist (asMap f) (asMap g) := by
  apply le_antisymm
  · obtain ⟨x,maximum⟩ := (p259_l46_max (f*g⁻¹)).1
    change Displacement (f*g⁻¹) ≤ _
    rw [← maximum]
    simpa [asMap] using ContinuousMap.dist_apply_le_dist (f := asMap f) (g := asMap g) (g⁻¹ x)
  apply ContinuousMap.dist_le_iff_of_nonempty.mpr
  intro x
  simpa [asMap,RightDistance,problem_12_1_7_distance] using
    (p259_l46_max (f*g⁻¹)).2 (Set.mem_range_self (g x))
abbrev RightDisplacementIsSupDistance := p260_l10 -- 260:10-17

theorem problem_12_1_19 (f g : IntervalGroup) :
    LeftDistance Displacement f g = dist (asMap f⁻¹) (asMap g⁻¹) := by
  simpa [LeftDistance,p258_l45,RightDistance,problem_12_1_7_distance] using p260_l10 f⁻¹ g⁻¹
abbrev LeftDisplacementMeasuresInverseMaps := problem_12_1_19 -- 269:20-21

theorem p260_l09_metrics : IsMetric (LeftDistance Displacement) ∧
    IsMetric (RightDistance Displacement) := by
  refine ⟨(problem_12_1_1 example_12_1_3).mpr p260_l09,
    (problem_12_1_7_a example_12_1_3.toLengthLaws).1,fun f g different => ?_⟩
  rw [p260_l10]
  exact dist_pos.mpr fun same => different (Homeomorph.ext fun x => DFunLike.congr_fun same x)
abbrev BothDisplacementDistancesSeparate := p260_l09_metrics -- 260:8-11

end Wilansky.TopologyForAnalysis.Chapter12
