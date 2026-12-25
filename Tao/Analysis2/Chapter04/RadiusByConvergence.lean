import Tao.Analysis2.Chapter04.WeightedPowerRatios

/-! Example 4.1.7 (PDF 81). Recover the radius from convergence and
divergence, having established them independently by the ratio test. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Filter Topology
open scoped ENNReal

/-- If the absolute ratios tend to a number greater than one,
the magnitudes eventually increase from a strictly positive value. -/
lemma ratioTestDivergence {u : ℕ → ℝ} {L : ℝ} (nonzero : ∀ i, u i ≠ 0)
    (ratios : Tendsto (absoluteRatios u) atTop (𝓝 L)) (above : 1 < L) :
    ¬ Tendsto u atTop (𝓝 0) := by
  obtain ⟨N, bound⟩ := eventually_atTop.1 (ratios.eventually (lt_mem_nhds above))
  have increasing (n : ℕ) (hn : N ≤ n) : |u N| ≤ |u n| := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn previous =>
      have step := (lt_div_iff₀ (abs_pos.mpr (nonzero n))).mp (bound n hn)
      rw [one_mul] at step
      exact previous.trans step.le
  intro tends
  obtain ⟨M, small⟩ := eventually_atTop.1
    (Metric.tendsto_nhds.mp tends |u N| (abs_pos.mpr (nonzero N)))
  have close := small (max N M) (le_max_right ..)
  rw [Real.dist_eq, sub_zero] at close
  exact close.not_ge (increasing _ (le_max_left ..))

theorem example_4_1_7_outer (x : ℝ) (h : 1 < |x-1|) :
    ¬ Chapter03.NumericalSeriesConverges (terms 1 (fun n => n) x) := by
  have away : x ≠ 1 := by rintro rfl; norm_num at h
  intro converges
  apply ratioTestDivergence (indexTailNonzero away) (example_4_1_7_ratio away) h
  have tail := (numericalTermsTendToZero converges).comp (tendsto_add_atTop_nat 1)
  apply tail.congr
  intro i
  rw [Function.comp_apply, indexTail, Nat.add_comm 1 i]

abbrev WeightedPowersDivergeOutside := example_4_1_7_outer

theorem example_4_1_7 : Radius (fun n => n) = 1 := by
  apply p081_l15 1
  · intro x hx
    apply example_4_1_7_inner
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp (by simpa using hx)
  · intro x hx
    apply example_4_1_7_outer
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp (by simpa using hx :
      ENNReal.ofReal 1 < ENNReal.ofReal |x-1|)).1

abbrev WeightedPowersUnitRadius := example_4_1_7

end

end Tao.Analysis2.Chapter04
