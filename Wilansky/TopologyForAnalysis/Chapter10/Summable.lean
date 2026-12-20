import Mathlib.Analysis.Normed.Lp.lpSpace
import Wilansky.TopologyForAnalysis.Chapter10.Families

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter10
open Topology TopologicalSpace Filter Set
variable {S X : Type*}

def p217_l55 (u : S → ℝ) := Function.support u
abbrev CoordinateSupport := @p217_l55

def p218_l04 (u : S → ℝ) := (CoordinateSupport u).Countable
abbrev CountablySupported := @p218_l04

def p218_l08 (u : S → ℝ) := CountablySupported u ∧ Summable (fun i => |u i|)
abbrev AbsolutelySummable := @p218_l08

abbrev p218_l09 (S : Type*) := lp (fun _ : S => ℝ) 1
abbrev SummableSpace := p218_l09

theorem p218_l09_iff (u : S → ℝ) : Memℓp u 1 ↔ AbsolutelySummable u := by
  constructor
  · intro member
    exact ⟨member.summable_of_one.countable_support, by
      simpa [Real.norm_eq_abs] using member.summable (by simp)⟩
  · intro absolute
    apply memℓp_gen
    simpa [Real.norm_eq_abs] using absolute.2
abbrev RealOneSummabilityCriterion := @p218_l09_iff

theorem p218_l10 (u : SummableSpace S) : ‖u‖ = ∑' i, |u i| := by
  simpa [Real.norm_eq_abs] using lp.norm_eq_tsum_rpow (by simp) u
abbrev AbsoluteSeriesNorm := @p218_l10

theorem p218_l12 {T : Type*} (perm : T ≃ S) (u : SummableSpace S) :
    (∑' j, |u (perm j)|) = ‖u‖ := by
  rw [p218_l10]; exact perm.tsum_eq (fun i => |u i|)
abbrev AbsoluteSeriesIndependentOfEnumeration := @p218_l12

theorem p218_l14 (u : S → ℝ) (finite : (CoordinateSupport u).Finite) : Memℓp u 1 :=
  (memℓp_zero finite).of_exponent_ge bot_le
abbrev FiniteSupportIsSummable := @p218_l14

theorem p218_l15 (u v : SummableSpace S) : dist u v = ∑' i, |u i - v i| := by
  rw [dist_eq_norm,p218_l10]; rfl
abbrev AbsoluteDifferenceMetric := @p218_l15

theorem p218_l16 (u v : SummableSpace S) : CountablySupported (fun i => u i - v i) :=
  ((p218_l09_iff _).mp (lp.memℓp (u - v))).1
abbrev DifferenceHasCountableSupport := @p218_l16

theorem p218_l17 (S : Type*) : MetrizableSpace (SummableSpace S) := inferInstance
abbrev SummableFunctionsMetrizable := p218_l17

theorem p218_l18 (S : Type*) : (∀ i : S, (0 : SummableSpace S) i = 0) ∧
    ‖(0 : SummableSpace S)‖ = 0 := ⟨fun _ => rfl, norm_zero⟩
abbrev SummableZeroFunction := p218_l18

theorem problem_10_3_3 (S : Type*) [Fintype S] :
    ∃ e : SummableSpace S ≃ (S → ℝ), ∀ u v, dist u v = ∑ i, |e u i - e v i| := by
  refine ⟨⟨fun u => u,fun f => ⟨f,Memℓp.all f⟩,fun _ => rfl,fun _ => rfl⟩,fun u v => ?_⟩
  rw [p218_l15,tsum_fintype]; rfl
abbrev FiniteCoordinateTaxicabSpace := problem_10_3_3

theorem problem_10_3_201 (S : Type*) : CompleteSpace (SummableSpace S) := inferInstance
abbrev SummableFunctionsComplete := problem_10_3_201

variable [TopologicalSpace X] {family : S → Set X} (finite : LocallyFinite family)
  (coordinate : S → C(X,ℝ)) (vanishes : ∀ i x, x ∉ family i → coordinate i x = 0)

include finite vanishes in
theorem p218_l27 (x : X) : (CoordinateSupport fun i => coordinate i x).Finite := by
  exact (finite.point_finite x).subset fun i active =>
    Classical.byContradiction fun missing => active (vanishes i x missing)
abbrev EachVectorFinitelySupported := @p218_l27

def p218_l25 (x : X) : SummableSpace S :=
  ⟨fun i => coordinate i x,p218_l14 _ (p218_l27 finite coordinate vanishes x)⟩
abbrev CoordinateVector := @p218_l25

include finite vanishes in
theorem lemma_10_3_1 : Continuous (CoordinateVector finite coordinate vanishes) := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨N,near,active⟩ := finite x
  let deviation (y : X) := ∑ i ∈ active.toFinset, |coordinate i y - coordinate i x|
  have continuous : Continuous deviation := continuous_finsetSum _ fun i _ =>
    ((coordinate i).continuous.sub continuous_const).abs
  have tends : Tendsto deviation (𝓝 x) (𝓝 0) := by
    simpa [show deviation x = 0 by simp [deviation]] using continuous.tendsto x
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply tends.congr'
  filter_upwards [near] with y inside
  rw [p218_l15]
  symmetry
  apply tsum_eq_sum
  intro i inactive
  have avoided : ¬(family i ∩ N).Nonempty := by simpa using inactive
  change |coordinate i y - coordinate i x| = 0
  rw [vanishes i y (fun hit => avoided ⟨y,hit,inside⟩),
    vanishes i x (fun hit => avoided ⟨x,hit,mem_of_mem_nhds near⟩),sub_self,abs_zero]
abbrev LocallyFiniteCoordinatesContinuous := @lemma_10_3_1

end Wilansky.TopologyForAnalysis.Chapter10
