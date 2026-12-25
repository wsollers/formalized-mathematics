import Tao.Analysis2.Chapter04.LinearCoefficientRadius

/-! Theorem 4.1.6(a), Exercise 4.1.1(a) (PDF 80–81).
First prove the divergence half of the root test for the ordered
partial sums. Then apply it at a point outside the radius. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Filter Topology
open scoped ENNReal

variable {a x : ℝ} {c : ℕ → ℝ}

/-- The summands are differences of successive partial sums. -/
lemma numericalTermsTendToZero {u : ℕ → ℝ} (series : Chapter03.NumericalSeriesConverges u) :
    Tendsto u atTop (𝓝 0) := by
  obtain ⟨L, limit⟩ := series
  have differences := (limit.comp (tendsto_add_atTop_nat 1)).sub limit
  rw [sub_self] at differences
  apply differences.congr
  intro n
  simp only [Function.comp_apply, Finset.sum_range_succ, add_sub_cancel_left]

lemma rootTestDivergence {u : ℕ → ℝ} (growth : (1 : EReal) < rootUpperLimit (coefficientRoots u)) :
    ¬ Chapter03.NumericalSeriesConverges u := by
  intro series
  obtain ⟨N, small⟩ := eventually_atTop.1
    (Metric.tendsto_nhds.mp (numericalTermsTendToZero series) 1 zero_lt_one)
  apply growth.not_ge
  apply iInf_le_of_le N
  refine iSup_le fun i => iSup_le fun hi => ?_
  have bound := small (i+1) (hi.trans (Nat.le_succ i))
  rw [Real.dist_eq, sub_zero] at bound
  rw [coefficientRootAt, ← EReal.coe_one]
  exact EReal.coe_le_coe_iff.mpr (Real.rpow_le_one (abs_nonneg _) bound.le (by positivity))

lemma powerTermRoot (a : ℝ) (c : ℕ → ℝ) (x : ℝ) (i : ℕ) :
    coefficientRoots (terms a c x) i = coefficientRoots c i * |x-a| := by
  rw [coefficientRootAt, coefficientRootAt, terms, PowerTerm, definition_4_1_1,
    abs_mul, abs_pow, Real.mul_rpow (abs_nonneg _) (by positivity),
    Real.pow_rpow_inv_natCast (abs_nonneg _) (Nat.succ_ne_zero i)]

/-- Every tail contains a root above each strict lower bound for the upper limit. -/
lemma exceedsInEveryTail {u : ℕ → ℝ} {r : ℝ} (below : (r : EReal) < rootUpperLimit u)
    (N : ℕ) : ∃ i ≥ N, r < u i := by
  by_contra! bound
  apply below.not_ge
  apply iInf_le_of_le N
  exact iSup_le fun i => iSup_le fun hi => EReal.coe_le_coe_iff.mpr (bound i hi)

theorem theorem_4_1_6_a (outside : Radius c < ENNReal.ofReal |x-a|) :
    ¬ Chapter03.NumericalSeriesConverges (terms a c x) := by
  have positive := ENNReal.ofReal_pos.mp (bot_le.trans_lt outside)
  obtain ⟨r, above, below⟩ := EReal.exists_between_coe_real ((outsideRadiusIff positive).mp outside)
  have large : 1 < r * |x-a| := (div_lt_iff₀ positive).mp
    (by simpa [one_div] using EReal.coe_lt_coe_iff.mp above)
  apply rootTestDivergence
  apply lt_of_lt_of_le (show (1:EReal) < ((r*|x-a|:ℝ):EReal) from EReal.coe_lt_coe_iff.mpr large)
  apply le_iInf
  intro N
  obtain ⟨i, hi, exceeds⟩ := exceedsInEveryTail below N
  apply le_iSup_of_le i
  apply le_iSup_of_le hi
  apply EReal.coe_le_coe_iff.mpr
  rw [powerTermRoot]
  exact mul_le_mul_of_nonneg_right exceeds.le positive.le

abbrev DivergesOutsideRadius := @theorem_4_1_6_a
abbrev exercise_4_1_1_a := @theorem_4_1_6_a
abbrev RootTestOutsideRadius := @exercise_4_1_1_a

end

end Tao.Analysis2.Chapter04
