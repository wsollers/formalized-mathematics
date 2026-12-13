import Bruckner.ElementaryRealAnalysis.Chapter03.Criteria

/-! Exercise 3.5.12. Index `0` of the difference sequence compares `x₂` with `x₁`. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset
open scoped Topology

abbrev exercise_3_5_12 (u : ℕ → ℝ) : Prop :=
  ∃ s, OrderedSum (fun k => |u (k + 1) - u k|) s

abbrev SequenceOfBoundedVariation := exercise_3_5_12

theorem exercise_3_5_12_a {u : ℕ → ℝ} (h : SequenceOfBoundedVariation u) :
    ∃ x, Tendsto u atTop (𝓝 x) := by
  obtain ⟨s, hs⟩ := theorem_3_14 (a := fun k => u (k + 1) - u k) h
  unfold OrderedSum definition_3_6 at hs
  refine ⟨s + u 0, ?_⟩
  simpa only [sum_range_sub, sub_add_cancel] using
    hs.add (tendsto_const_nhds : Tendsto (fun _ : ℕ => u 0) atTop (𝓝 (u 0)))

abbrev BoundedVariationForcesASequenceLimit := @exercise_3_5_12_a

theorem exercise_3_5_12_b :
    ∃ u : ℕ → ℝ, (∃ x, Tendsto u atTop (𝓝 x)) ∧ ¬ SequenceOfBoundedVariation u := by
  obtain ⟨a, ha, hd⟩ := p157_l23.1
  refine ⟨fun n => ∑ k ∈ range n, a k, ha, ?_⟩
  simpa only [SequenceOfBoundedVariation, exercise_3_5_12, sum_range_succ,
    add_sub_cancel_left, AbsolutelyConvergent, definition_3_15] using hd

abbrev ConvergentSequenceOfUnboundedVariation := exercise_3_5_12_b

theorem exercise_3_5_12_c {u : ℕ → ℝ} {x : ℝ} (hu : Tendsto u atTop (𝓝 x))
    (hm : Monotone u ∨ Antitone u) : SequenceOfBoundedVariation u := by
  have hc : Tendsto (fun _ : ℕ => u 0) atTop (𝓝 (u 0)) := tendsto_const_nhds
  unfold SequenceOfBoundedVariation exercise_3_5_12 OrderedSum definition_3_6
  rcases hm with hm | hm
  · refine ⟨x - u 0, ?_⟩
    have he (k : ℕ) : |u (k + 1) - u k| = u (k + 1) - u k :=
      abs_of_nonneg (sub_nonneg.mpr (hm (Nat.le_succ k)))
    simpa only [he, sum_range_sub] using hu.sub hc
  · refine ⟨u 0 - x, ?_⟩
    have he (k : ℕ) : |u (k + 1) - u k| = u k - u (k + 1) := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hm (Nat.le_succ k)))]
    simpa only [he, sum_range_sub'] using hc.sub hu

abbrev MonotoneLimitsGiveBoundedVariation := @exercise_3_5_12_c

private theorem variationIff (u : ℕ → ℝ) :
    SequenceOfBoundedVariation u ↔ Summable (fun k => u (k + 1) - u k) := by
  exact definition_3_15_iff _

theorem exercise_3_5_12_d {u v : ℕ → ℝ} (hu : SequenceOfBoundedVariation u)
    (hv : SequenceOfBoundedVariation v) (c d : ℝ) :
    SequenceOfBoundedVariation (fun k => c * u k + d * v k) := by
  apply (variationIff _).mpr
  have h := (((variationIff _).mp hu).mul_left c).add (((variationIff _).mp hv).mul_left d)
  exact h.congr (fun k => by ring)

abbrev BoundedVariationLinearCombination := @exercise_3_5_12_d

private theorem productBound {a b : ℕ → ℝ} {x : ℝ} (ha : Summable a)
    (hb : Tendsto b atTop (𝓝 x)) : Summable (fun k => a k * b k) := by
  obtain ⟨M, hM⟩ := hb.abs.bddAbove_range
  refine (ha.abs.mul_right M).of_norm_bounded (fun k => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hM (Set.mem_range_self k)) (abs_nonneg _)

theorem exercise_3_5_12_e {u v : ℕ → ℝ} (hu : SequenceOfBoundedVariation u)
    (hv : SequenceOfBoundedVariation v) : SequenceOfBoundedVariation (fun k => u k * v k) := by
  obtain ⟨_, hx⟩ := exercise_3_5_12_a hu
  obtain ⟨_, hy⟩ := exercise_3_5_12_a hv
  have h₁ := productBound ((variationIff _).mp hu) (hy.comp (tendsto_add_atTop_nat 1))
  have h₂ := productBound ((variationIff _).mp hv) hx
  apply (variationIff _).mpr
  exact (h₁.add h₂).congr (fun k => by simp only [Function.comp_def]; ring)

abbrev BoundedVariationProduct := @exercise_3_5_12_e

end Bruckner.ElementaryRealAnalysis.Chapter03
