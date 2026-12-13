import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Instances.Real.Lemmas

/-! §§3.4–3.4.1. The book's `a₁` is `a 0`. A prefix of length `n` has exactly `n` terms. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset
open scoped Topology

abbrev definition_3_6 (a : ℕ → ℝ) (x : ℝ) : Prop :=
  Tendsto (fun n => ∑ k ∈ range n, a k) atTop (𝓝 x)

abbrev OrderedSum := definition_3_6

theorem p143_l06 (a : ℕ → ℝ) (x : ℝ) :
    OrderedSum a x ↔ Tendsto (fun n => ∑ k ∈ range (n + 1), a k) atTop (𝓝 x) := by
  exact (tendsto_add_atTop_iff_nat (f := fun n => ∑ k ∈ range n, a k) 1).symm

abbrev OrderedSumStartsAtFirstTerm := p143_l06

theorem p149_l27 {a : ℕ → ℝ} {x : ℝ} (h : OrderedSum a x) :
    Tendsto a atTop (𝓝 0) := by
  have hs := (p143_l06 a x).mp h
  unfold OrderedSum definition_3_6 at h
  simpa only [sum_range_succ, add_sub_cancel_left, sub_self] using hs.sub h

abbrev OrderedTermsTendToZero := @p149_l27

theorem p143_l09 (a : ℕ → ℝ) (x : ℝ) :
    (OrderedSum a x ↔ HasSum a x (SummationFilter.conditional ℕ)) ∧
      (HasSum a x → OrderedSum a x) := by
  refine ⟨?_, fun h => h.tendsto_sum_nat⟩
  simp only [OrderedSum, definition_3_6, HasSum,
    SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff, Function.comp_def]

abbrev OrderedAndUnorderedSums := p143_l09

theorem theorem_3_7 {a : ℕ → ℝ} {x y : ℝ} (hx : OrderedSum a x) (hy : OrderedSum a y) :
    x = y := by
  exact tendsto_nhds_unique hx hy

abbrev OrderedSumUnique := @theorem_3_7

theorem theorem_3_8 {a b : ℕ → ℝ} {x y : ℝ} (ha : OrderedSum a x) (hb : OrderedSum b y) :
    OrderedSum (fun k => a k + b k) (x + y) := by
  unfold OrderedSum definition_3_6 at *
  simpa only [sum_add_distrib] using ha.add hb

abbrev OrderedSumOfTermwiseSum := @theorem_3_8

theorem theorem_3_9 {a : ℕ → ℝ} {x : ℝ} (ha : OrderedSum a x) (c : ℝ) :
    OrderedSum (fun k => c * a k) (c * x) := by
  unfold OrderedSum definition_3_6 at *
  simpa only [← mul_sum] using ha.const_mul c

abbrev OrderedSumOfScalarMultiple := @theorem_3_9

theorem theorem_3_10 {a b : ℕ → ℝ} {x y : ℝ} (ha : OrderedSum a x) (hb : OrderedSum b y)
    (h : ∀ k, a k ≤ b k) : x ≤ y := by
  exact le_of_tendsto_of_tendsto' ha hb (fun _ => sum_le_sum fun k _ => h k)

abbrev OrderedSumComparison := @theorem_3_10

theorem p145_l26 (a : ℕ → ℝ) (m : ℕ) (x : ℝ) :
    OrderedSum a x ↔ OrderedSum (fun k => a (m + k)) (x - ∑ k ∈ range m, a k) := by
  have split (n : ℕ) : ∑ k ∈ range (n + m), a k =
      (∑ k ∈ range n, a (m + k)) + ∑ k ∈ range m, a k := by
    rw [Nat.add_comm n m, sum_range_add, add_comm]
  unfold OrderedSum definition_3_6
  rw [← tendsto_add_atTop_iff_nat m]
  simp only [split]
  have hc : Tendsto (fun _ : ℕ => ∑ k ∈ range m, a k) atTop (𝓝 (∑ k ∈ range m, a k)) :=
    tendsto_const_nhds
  constructor
  · intro h
    simpa only [add_sub_cancel_right] using h.sub hc
  · intro h
    simpa only [sub_add_cancel] using h.add hc

abbrev OrderedTailValue := p145_l26

theorem theorem_3_11 (a : ℕ → ℝ) (m : ℕ) :
    (∃ x, OrderedSum a x) ↔ ∃ y, OrderedSum (fun k => a (m + k)) y := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨_, (p145_l26 a m x).mp hx⟩
  · rintro ⟨y, hy⟩
    refine ⟨y + ∑ k ∈ range m, a k, (p145_l26 a m _).mpr ?_⟩
    simpa only [add_sub_cancel_right] using hy

abbrev OrderedConvergenceIffTailConverges := theorem_3_11

/-- Theorems 2.8, 2.15, 2.14 and 2.18 apply to prefixes. For the last
property, shift their indices and subtract the constant initial block. -/
theorem exercise_3_4_2 (a b : ℕ → ℝ) (x y c : ℝ) (m : ℕ)
    (ha : OrderedSum a x) (hb : OrderedSum b y) :
    (∀ z, OrderedSum a z → x = z) ∧ OrderedSum (fun k => a k + b k) (x + y) ∧
    OrderedSum (fun k => c * a k) (c * x) ∧ ((∀ k, a k ≤ b k) → x ≤ y) ∧
    ((∃ z, OrderedSum a z) ↔ ∃ z, OrderedSum (fun k => a (m + k)) z) := by
  exact ⟨fun _ => theorem_3_7 ha, theorem_3_8 ha hb, theorem_3_9 ha c,
    theorem_3_10 ha hb, theorem_3_11 a m⟩

abbrev SeriesLawsFromSequenceLimits := exercise_3_4_2

end Bruckner.ElementaryRealAnalysis.Chapter03
