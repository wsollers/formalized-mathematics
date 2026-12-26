import Tao.Analysis2.Chapter04.ComplexConvergence

/-! Exercise 4.6.12, first part (PDF 101). Use the strict ratio
conditions on the real series of moduli. In the convergent case
recover the ordered sum by taking the real and imaginary parts. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Filter Topology

variable {u : ℕ → ℂ}

def complexRatios (u : ℕ → ℂ) (n : ℕ) := ‖u (n+1) / u n‖

theorem complexRatiosEq (u : ℕ → ℂ) :
    complexRatios u = fun n => ‖u (n+1)‖ / ‖u n‖ := by
  funext n
  rw [complexRatios, norm_div]

/-- The lower limit uses the same closed tails as the upper limit
from §4.1, with infima and suprema interchanged. -/
def ratioLowerLimit (ratios : ℕ → ℝ) : EReal :=
  ⨆ N : ℕ, ⨅ i ≥ N, (ratios i : EReal)

theorem exercise_4_6_12_ratio (hn : ∀ n, u n ≠ 0) :
    (rootUpperLimit (complexRatios u) < 1 →
      Summable (fun n => ‖u n‖) ∧ ∃ z, complexSumsTo u z) ∧
    (1 < ratioLowerLimit (complexRatios u) →
      (¬∃ z, complexSumsTo u z) ∧ ¬Summable (fun n => ‖u n‖)) := by
  have positive (n : ℕ) : 0 < ‖u n‖ := (p099_l17 (hn n)).1
  rw [complexRatiosEq]
  constructor
  · intro below
    obtain ⟨q, above, less⟩ := EReal.exists_between_coe_real below
    have small : q < 1 := EReal.coe_lt_coe_iff.mp (by rwa [EReal.coe_one])
    obtain ⟨N, bound⟩ := belowOnSomeTail above
    have ratioPositive := (div_pos (positive (N+1)) (positive N)).trans (bound N le_rfl)
    have estimate (k : ℕ) : ‖u (N+k)‖ ≤ ‖u N‖ * q^k := by
      induction k with
      | zero => simp
      | succ k previous =>
        have step := (div_lt_iff₀ (positive (N+k))).mp (bound (N+k) (Nat.le_add_right _ _))
        rw [pow_succ, ← mul_assoc, mul_comm _ q]
        exact step.le.trans (mul_le_mul_of_nonneg_left previous ratioPositive.le)
    have absolute : Summable (fun n => ‖u n‖) := by
      apply (summable_nat_add_iff N).mp
      apply Summable.of_norm_bounded ((summable_geometric_of_lt_one ratioPositive.le small).mul_left ‖u N‖)
      intro k
      rw [Real.norm_eq_abs, abs_norm, Nat.add_comm k N]
      exact estimate k
    exact ⟨absolute, complexSumOfSummableNorm absolute⟩
  · intro above
    obtain ⟨N, larger⟩ := lt_iSup_iff.mp above
    have increasing (n : ℕ) (later : N ≤ n) : ‖u N‖ ≤ ‖u n‖ := by
      induction n, later using Nat.le_induction with
      | base => exact le_rfl
      | succ n later previous =>
        have large : 1 < ‖u (n+1)‖ / ‖u n‖ := by
          apply EReal.coe_lt_coe_iff.mp
          rw [EReal.coe_one]
          exact larger.trans_le (iInf_le_of_le n (iInf_le_of_le later le_rfl))
        exact previous.trans ((one_lt_div (positive n)).mp large).le
    have nonvanishing : ¬ Tendsto (fun n => ‖u n‖) atTop (𝓝 0) := by
      intro vanishes
      obtain ⟨n, later, small⟩ := ((eventually_ge_atTop N).and
        (vanishes.eventually (gt_mem_nhds (positive N)))).exists
      exact small.not_ge (increasing n later)
    exact ⟨fun ⟨_, converges⟩ => nonvanishing (complexTermsNull converges),
      fun absolute => nonvanishing absolute.tendsto_atTop_zero⟩

abbrev ComplexRatioTest := @exercise_4_6_12_ratio

end

end Tao.Analysis2.Chapter04
