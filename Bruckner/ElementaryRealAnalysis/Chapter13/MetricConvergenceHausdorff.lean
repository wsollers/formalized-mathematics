import Bruckner.ElementaryRealAnalysis.Chapter13.MetricConvergence
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! Exercise 13.4.16. Keep membership in the family of nonempty closed
subsets of the unit interval explicit, including the limiting singleton. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Filter Set Metric
open scoped Topology

def closedUnitMember13 (A : Set ℝ) := A.Nonempty ∧ IsClosed A ∧ A ⊆ Icc 0 1

private theorem singletonMember13 {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    closedUnitMember13 {x} :=
  ⟨singleton_nonempty _, isClosed_singleton, singleton_subset_iff.mpr hx⟩

private theorem shrinking13 (A : ℕ → Set ℝ) (c : ℝ) (r : ℕ → ℝ)
    (hc : c ∈ Icc (0 : ℝ) 1) (hr : Tendsto r atTop (𝓝 0))
    (hr₀ : ∀ k, 0 ≤ r k) (ha : ∀ k, closedUnitMember13 (A k))
    (hd : ∀ k, ∀ x ∈ A k, |x - c| ≤ r k) :
    closedUnitMember13 {c} ∧ (∀ k, closedUnitMember13 (A k)) ∧
      Tendsto (fun k => hausdorffDist (A k) {c}) atTop (𝓝 0) := by
  refine ⟨singletonMember13 hc, ha, squeeze_zero (fun _ => hausdorffDist_nonneg) ?_ hr⟩
  intro k
  refine hausdorffDist_le_of_mem_dist (hr₀ k) ?_ ?_
  · exact fun x hx => ⟨c, rfl, by rw [Real.dist_eq]; exact hd k x hx⟩
  · rintro x (rfl : x = c)
    obtain ⟨y, hy⟩ := (ha k).1
    exact ⟨y, hy, by rw [dist_comm, Real.dist_eq]; exact hd k y hy⟩

theorem exercise_13_4_16_a :
    closedUnitMember13 {0} ∧ (∀ k, closedUnitMember13 (Icc 0 (unitFraction13 k))) ∧
      Tendsto (fun k => hausdorffDist (Icc 0 (unitFraction13 k)) {0}) atTop (𝓝 0) := by
  refine shrinking13 _ _ unitFraction13 (left_mem_Icc.mpr zero_le_one) unitFraction13_tendsto
    (fun k => (unitFraction13_mem k).1) ?_ ?_
  · intro k
    exact ⟨nonempty_Icc.mpr (unitFraction13_mem k).1, isClosed_Icc,
      Icc_subset_Icc le_rfl (unitFraction13_mem k).2⟩
  · intro k x hx
    rw [sub_zero, abs_of_nonneg hx.1]
    exact hx.2

abbrev ShrinkingLeftIntervalsApproachZeroSingleton := exercise_13_4_16_a

theorem exercise_13_4_16_b :
    closedUnitMember13 {0} ∧ (∀ k, closedUnitMember13 {unitFraction13 k}) ∧
      Tendsto (fun k => hausdorffDist {unitFraction13 k} {0}) atTop (𝓝 0) := by
  refine ⟨singletonMember13 (left_mem_Icc.mpr zero_le_one),
    fun k => singletonMember13 (unitFraction13_mem k), ?_⟩
  simpa only [hausdorffDist_singleton] using tendsto_iff_dist_tendsto_zero.mp unitFraction13_tendsto

abbrev UnitFractionSingletonsApproachZeroSingleton := exercise_13_4_16_b

def centeredInterval13 (k : ℕ) :=
  Icc (1 / 2 - unitFraction13 (k + 1)) (1 / 2 + unitFraction13 (k + 1))

theorem exercise_13_4_16_c :
    closedUnitMember13 {1 / 2} ∧ (∀ k, closedUnitMember13 (centeredInterval13 k)) ∧
      Tendsto (fun k => hausdorffDist (centeredInterval13 k) {1 / 2}) atTop (𝓝 0) := by
  refine shrinking13 _ _ (fun k => unitFraction13 (k + 1)) (by norm_num)
    (unitFraction13_tendsto.comp (tendsto_add_atTop_nat 1))
    (fun k => (unitFraction13_mem _).1) ?_ ?_
  · intro k
    have hp := (unitFraction13_mem (k + 1)).1
    have hm : unitFraction13 (k + 1) ≤ 1 / 2 := by
      unfold unitFraction13
      apply div_le_div_of_nonneg_left zero_le_one (by norm_num)
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) k]
    exact ⟨nonempty_Icc.mpr (by linarith), isClosed_Icc,
      Icc_subset_Icc (by linarith) (by linarith)⟩
  · intro k x hx
    exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩

abbrev CenteredIntervalsApproachMidpointSingleton := exercise_13_4_16_c

end Bruckner.ElementaryRealAnalysis.Chapter13
