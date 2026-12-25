import Tao.Analysis2.Chapter04.RootTestDivergence

/-! Theorem 4.1.6(b), Exercise 4.1.1(b) (PDF 80–81).
Prove the convergence half of the root test by comparison with a
geometric series. Apply it at a point strictly inside the radius. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Filter Topology
open scoped ENNReal

variable {a x : ℝ} {c : ℕ → ℝ}

/-- A strict upper bound for the upper limit bounds all the entries in some tail. -/
lemma belowOnSomeTail {u : ℕ → ℝ} {r : ℝ} (above : rootUpperLimit u < (r : EReal)) :
    ∃ N, ∀ i ≥ N, u i < r := by
  unfold rootUpperLimit at above
  obtain ⟨N, small⟩ := iInf_lt_iff.mp above
  refine ⟨N, fun i hi => EReal.coe_lt_coe_iff.mp ?_⟩
  apply lt_of_le_of_lt _ small
  apply le_iSup_of_le i
  apply le_iSup_of_le hi
  exact le_rfl

lemma rootTestConvergence {u : ℕ → ℝ}
    (growth : rootUpperLimit (coefficientRoots u) < (1 : EReal)) :
    Chapter03.AbsolutelyConvergentNumericalSeries u := by
  obtain ⟨q, above, below⟩ := EReal.exists_between_coe_real growth
  have nonnegative : 0 ≤ q :=
    EReal.coe_le_coe_iff.mp (by rw [EReal.coe_zero]; exact (remark_4_1_4 u).2.1.trans above.le)
  have small : q < 1 := EReal.coe_lt_coe_iff.mp (by rwa [EReal.coe_one])
  obtain ⟨N, bound⟩ := belowOnSomeTail above
  have geometric : ∀ᶠ n in atTop, |u n| ≤ q^n := by
    filter_upwards [eventually_ge_atTop (N+1)] with n hn
    cases n with
    | zero => omega
    | succ i =>
      have root := bound i (Nat.le_of_succ_le_succ hn)
      rw [coefficientRootAt] at root
      have powers := pow_le_pow_left₀ (Real.rpow_nonneg (abs_nonneg _) _) root.le (i+1)
      rw [Real.rpow_inv_natCast_pow (abs_nonneg _) (Nat.succ_ne_zero i)] at powers
      exact powers
  have summable : Summable (fun n => |u n|) := by
    apply Summable.of_norm_bounded_eventually_nat (summable_geometric_of_lt_one nonnegative small)
    simpa only [Real.norm_eq_abs, abs_abs] using geometric
  exact ⟨_, summable.hasSum.tendsto_sum_nat⟩

theorem theorem_4_1_6_b (inside : ENNReal.ofReal |x-a| < Radius c) :
    Chapter03.AbsolutelyConvergentNumericalSeries (terms a c x) := by
  by_cases center : x = a
  · subst x
    exact (p079_l25 a c).2
  have positive := abs_pos.mpr (sub_ne_zero.mpr center)
  obtain ⟨r, above, below⟩ :=
    EReal.exists_between_coe_real ((insideRadiusIff positive).mp inside)
  have small : r * |x-a| < 1 := (lt_div_iff₀ positive).mp
    (by simpa [one_div] using EReal.coe_lt_coe_iff.mp below)
  obtain ⟨N, bound⟩ := belowOnSomeTail above
  apply rootTestConvergence
  apply lt_of_le_of_lt _ (show ((r*|x-a|:ℝ):EReal) < 1 from EReal.coe_lt_coe_iff.mpr small)
  apply iInf_le_of_le N
  refine iSup_le fun i => iSup_le fun hi => EReal.coe_le_coe_iff.mpr ?_
  rw [powerTermRoot]
  exact mul_le_mul_of_nonneg_right (bound i hi).le positive.le

abbrev AbsolutelyConvergesInsideRadius := @theorem_4_1_6_b
abbrev exercise_4_1_1_b := @theorem_4_1_6_b
abbrev RootTestInsideRadius := @exercise_4_1_1_b

end

end Tao.Analysis2.Chapter04
