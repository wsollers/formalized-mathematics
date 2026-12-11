import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Order.Compact
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Tactic.Linarith

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section6_2
open Function Set Filter
open scoped Topology NNReal
universe u

theorem exercise_1 :
    (∀ {α : Type u} (f g : α → α), Function.Commute f g → MapsTo f (fixedPoints g) (fixedPoints g)) ∧
    (∀ {α : Type u} (f : α → α) (n : ℕ) (x : α), IsFixedPt f^[n] x →
      (∀ y, IsFixedPt f^[n] y → y = x) → IsFixedPt f x ∧ ∀ y, IsFixedPt f y → y = x) ∧
    (∀ {α : Type u} [MetricSpace α] [CompleteSpace α] [Nonempty α]
      (f : α → α) (n : ℕ) (K : ℝ≥0), ContractingWith K f^[n] → ∃! x, IsFixedPt f x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro α f g h x hx
    exact hx.map h
  · intro α f n x hx hu
    refine ⟨hu (f x) ?_, fun y hy => hu y (hy.iterate n)⟩
    change f^[n] (f x) = f x
    rw [← iterate_succ_apply, iterate_succ_apply', hx.eq]
  · intro α _ _ _ f n K hf
    exact ⟨hf.fixedPoint f^[n], hf.isFixedPt_fixedPoint_iterate,
      fun y hy => hf.fixedPoint_unique (hy.iterate n)⟩
abbrev CommutingMapsAndContractingIterates := exercise_1

theorem exercise_2 {α : Type u} [MetricSpace α] [CompleteSpace α] [Nonempty α]
    (f g : α → α) (K : ℝ≥0) (hf : ContractingWith K f) (hfg : Function.Commute f g) :
    ∃! x, IsFixedPt f x ∧ IsFixedPt g x := by
  refine ⟨hf.fixedPoint f, ⟨hf.fixedPoint_isFixedPt, ?_⟩,
    fun y hy => hf.fixedPoint_unique hy.1⟩
  exact hf.fixedPoint_unique (hf.fixedPoint_isFixedPt.map hfg.symm)
abbrev CommutingContractionJointFixedPoint := @exercise_2

theorem exercise_3 {α : Type u} [MetricSpace α] [CompactSpace α] [Nonempty α]
    (f : α → α) (hf : ∀ x y, x ≠ y → dist (f x) (f y) < dist x y) :
    ∃! x, IsFixedPt f x := by
  have hl : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul (fun x y => by
    by_cases h : x = y
    · subst y; simp
    · simpa using (hf x y h).le)
  have hc : Continuous (fun x => dist x (f x)) := continuous_id.dist hl.continuous
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  have hfix : IsFixedPt f x := by
    by_contra h
    have hlt := hf x (f x) (Ne.symm h)
    exact (not_lt_of_ge (hx (mem_univ (f x)))) hlt
  refine ⟨x,hfix,fun y hy => ?_⟩
  by_contra h
  have hlt := hf y x h
  rw [hy.eq, hfix.eq] at hlt
  exact lt_irrefl _ hlt
abbrev EdelsteinFixedPoint := @exercise_3

theorem exercise_4 {α : Type u} [MetricSpace α]
    (f : α → α) (g : ℕ → α → α) (K : ℝ≥0) (hf : ContractingWith K f)
    (x : α) (s : ℕ → α) (hx : IsFixedPt f x) (hs : ∀ n, IsFixedPt (g n) (s n))
    (hu : TendstoUniformly g f atTop) : Tendsto s atTop (nhds x) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hpos := hf.one_sub_K_pos
  have hh := Metric.tendstoUniformly_iff.mp hu (ε * (1-K)) (mul_pos hε hpos)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hh
  refine ⟨N,fun n hn => ?_⟩
  have he := hN n hn (s n)
  rw [(hs n).eq] at he
  exact (hf.dist_le_of_fixedPoint (s n) hx).trans_lt ((div_lt_iff₀ hpos).mpr (by simpa only [dist_comm] using he))
abbrev UniformLimitContractionFixedPoints := @exercise_4
end Kaplansky.SetTheoryAndMetricSpaces.Section6_2

