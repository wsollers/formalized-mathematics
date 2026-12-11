import Kaplansky.SetTheoryAndMetricSpaces.Section4_3.ClosureCardinality
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.MetricSpace.Perfect
import Mathlib.Topology.Instances.Rat
import Mathlib.Tactic.Linarith

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section5_2
open Set Filter TopologicalSpace
open scoped Topology Cardinal
universe u

abbrev separable (α : Type u) [TopologicalSpace α] := SeparableSpace α
abbrev Separable := separable
abbrev openBase {α : Type u} [TopologicalSpace α] (B : Set (Set α)) := IsTopologicalBasis B
abbrev OpenBase := @openBase
def condensationPoint {α : Type u} [TopologicalSpace α] (x : α) : Prop :=
  ∀ U ∈ nhds x, ¬ U.Countable
abbrev CondensationPoint := @condensationPoint

theorem theorem_58 {α : Type u} [MetricSpace α] (S : Set α) (hS : Dense S) :
    IsTopologicalBasis {U : Set α | ∃ x ∈ S, ∃ r : ℚ, U = Metric.ball x (r : ℝ)} := by
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro U ⟨x, _, r, rfl⟩; exact Metric.isOpen_ball
  · intro x U hx hU
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hU x hx
    obtain ⟨r, hr0, hrε⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 2 by linarith)
    obtain ⟨y, hyS, hy⟩ := hS.exists_dist_lt x hr0
    refine ⟨Metric.ball y (r : ℝ), ⟨y, hyS, r, rfl⟩, hy, ?_⟩
    intro z hz
    apply hb
    have htriangle := dist_triangle z y x
    have hy' : dist y x < (r : ℝ) := by simpa only [dist_comm] using hy
    change dist z y < (r : ℝ) at hz
    change dist z x < ε
    linarith
abbrev RationalBallsAtDenseCentersFormBase := @theorem_58

theorem theorem_59 (α : Type u) [MetricSpace α] :
    (SeparableSpace α ↔ SecondCountableTopology α) ∧
    (SecondCountableTopology α ↔ LindelofSpace α) := by
  constructor
  · exact ⟨fun _ => UniformSpace.secondCountable_of_separable α, fun _ => inferInstance⟩
  · exact ⟨fun _ => inferInstance, fun _ => inferInstance⟩
abbrev SeparabilityCountableBaseAndLindelofEquivalence := theorem_59

theorem theorem_60 (α : Type u) [MetricSpace α] [SeparableSpace α] :
    Cardinal.mk α ≤ Cardinal.continuum := by
  obtain ⟨S, hSc, hSd⟩ := exists_countable_dense α
  have h := Section4_3.exercise_11 S hSc
  rw [hSd.closure_eq] at h
  simpa only [Cardinal.mk_univ] using h
abbrev SeparableMetricSpaceHasCardinalityAtMostContinuum := theorem_60

theorem theorem_61 (α : Type u) [MetricSpace α] [SeparableSpace α] :
    {x : α | ¬ condensationPoint x}.Countable := by
  haveI : SecondCountableTopology α := UniformSpace.secondCountable_of_separable α
  obtain ⟨B, hBc, _, hB⟩ := exists_countable_basis α
  have hc : (⋃ U ∈ {U ∈ B | U.Countable}, U).Countable :=
    (hBc.mono (sep_subset _ _)).biUnion fun _ h => h.2
  apply hc.mono
  intro x hx
  have hn : ∃ U ∈ nhds x, U.Countable := by
    simpa only [mem_setOf_eq, condensationPoint, not_forall, not_not, exists_prop] using hx
  obtain ⟨U, hU, hcU⟩ := hn
  obtain ⟨V, hVB, hxV, hVU⟩ := hB.mem_nhds_iff.mp hU
  exact mem_biUnion ⟨hVB, hcU.mono hVU⟩ hxV
abbrev AllButCountablyManyPointsAreCondensationPoints := theorem_61

theorem theorem_62 (α : Type u) [MetricSpace α] [CompleteSpace α] [SeparableSpace α]
    (hα : ¬ _root_.Countable α) : Cardinal.mk α = Cardinal.continuum := by
  apply le_antisymm (theorem_60 α)
  have hunc : ¬ (univ : Set α).Countable := by simpa only [countable_univ_iff] using hα
  obtain ⟨f, _, _, hf⟩ := isClosed_univ.exists_nat_bool_injection_of_not_countable hunc
  have h := Cardinal.lift_mk_le'.mpr ⟨⟨f, hf⟩⟩
  simpa only [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.lift_ofNat,
    Cardinal.lift_aleph0, Cardinal.two_power_aleph0, Cardinal.lift_continuum, Cardinal.lift_uzero] using h
abbrev UncountablePolishSpaceHasContinuumCardinality := theorem_62

end Kaplansky.SetTheoryAndMetricSpaces.Section5_2
