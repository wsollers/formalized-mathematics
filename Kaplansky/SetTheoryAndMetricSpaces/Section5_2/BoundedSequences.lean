import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Instances.Nat
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section5_2
open Set TopologicalSpace
open scoped BoundedContinuousFunction Cardinal

theorem exercise_9 : ¬ SeparableSpace (ℕ →ᵇ ℝ) := by
  intro hsep
  let f : (ℕ → Bool) → (ℕ →ᵇ ℝ) := fun b =>
    BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun n => if b n then 1 else 0) 1
      (fun n => by cases b n <;> norm_num)
  have hd (b c : ℕ → Bool) (hbc : b ≠ c) : 1 ≤ dist (f b) (f c) := by
    obtain ⟨n, hn⟩ := Function.ne_iff.mp hbc
    have h := BoundedContinuousFunction.dist_coe_le_dist (f := f b) (g := f c) n
    change dist (if b n then (1 : ℝ) else 0) (if c n then 1 else 0) ≤ dist (f b) (f c) at h
    cases hb : b n <;> cases hc : c n <;> simp_all [Real.dist_eq]
  have hcount : _root_.Countable (ℕ → Bool) :=
    Pairwise.countable_of_isOpen_disjoint
      (s := fun b => Metric.ball (f b) (1 / 3))
      (fun b c hbc => Metric.ball_disjoint_ball (by linarith [hd b c hbc]))
      (fun _ => Metric.isOpen_ball) (fun b => ⟨f b, Metric.mem_ball_self (by norm_num)⟩)
  have hc := Cardinal.mk_le_aleph0_iff.mpr hcount
  have he : Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by
    simp only [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat,
      Cardinal.lift_id, Cardinal.two_power_aleph0]
  exact Cardinal.aleph0_lt_continuum.not_ge (he ▸ hc)
abbrev BoundedRealSequencesNotSeparable := exercise_9

end Kaplansky.SetTheoryAndMetricSpaces.Section5_2
