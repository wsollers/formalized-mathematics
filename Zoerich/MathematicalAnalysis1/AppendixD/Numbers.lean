import Zoerich.MathematicalAnalysis1.Chapter05.ComplexSeries
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.Normed.Ring.InfiniteSum

namespace Zoerich.MathematicalAnalysis1.AppendixD
noncomputable section
open Finset
open scoped Real

theorem p593_l04 (N k : ℕ) (hk : 0 < k) :
    (∑ j ∈ range N with 0 < j, (j : ℚ)^k) =
      1 / (k+1 : ℚ) * ∑ i ∈ range (k+1),
        ((k+1).choose i : ℚ) * bernoulli i * (N : ℚ)^(k+1-i) := by
  rw [sum_filter]
  calc
    _ = ∑ j ∈ range N, (j : ℚ)^k := by
      apply sum_congr rfl
      intro j _
      cases j <;> simp [hk.ne']
    _ = _ := by
      rw [sum_range_pow, mul_sum]
      exact sum_congr rfl fun i _ => by ring
abbrev PositivePowerSums := @p593_l04

abbrev p593_l12 := @Nat.choose_eq_factorial_div_factorial
abbrev BinomialFactorialRatio := @p593_l12

abbrev p593_l15 := bernoulli
abbrev NegativeFirstConvention := @p593_l15

abbrev p593_l17 := @bernoulliPowerSeries_mul_exp_sub_one
abbrev FormalBernoulliSeries := @p593_l17

def coeffB (n : ℕ) : ℂ := (bernoulli n : ℂ) / n.factorial

private lemma convolution (n : ℕ) :
    (∑ i ∈ range (n+1), coeffB i / ((n-i).factorial : ℂ)) =
      coeffB n + if n = 1 then 1 else 0 := by
  have h := bernoulliPowerSeries_mul_exp_sub_one ℂ
  rw [mul_sub, mul_one, sub_eq_iff_eq_add, add_comm] at h
  have e := congrArg (PowerSeries.coeff n) h
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
  simpa [coeffB, bernoulliPowerSeries, PowerSeries.coeff_X, PowerSeries.coeff_exp,
    div_eq_mul_inv] using e

private lemma coeff_bound (n : ℕ) : ‖coeffB n‖ ≤ 2^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · simp [hz, coeffB]
    have h := convolution (n+1)
    rw [sum_range_succ, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one,
      if_neg (by omega : n+1 ≠ 1), add_zero, add_left_eq_self, sum_range_succ,
      Nat.add_sub_cancel_left, Nat.factorial_one, Nat.cast_one, div_one] at h
    rw [eq_neg_of_add_eq_zero_right h, norm_neg]
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun i => (2 : ℝ)^i) ?_).trans ?_)
    · intro i hi
      rw [norm_div, Complex.norm_natCast]
      exact (div_le_self (norm_nonneg _) (by exact_mod_cast
        (show 1 ≤ (n+1-i).factorial from Nat.factorial_pos _))).trans
        (ih i (mem_range.mp hi))
    · have e := geom_sum_mul (2 : ℝ) n
      linarith

lemma summableB {z : ℂ} (hz : ‖z‖ < 1/2) :
    Summable (fun n => ‖coeffB n * z^n‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (f := fun n => (2 * ‖z‖)^n) ?_
    (summable_geometric_of_lt_one (by positivity) (by linarith))
  intro n
  rw [norm_mul, norm_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right (coeff_bound n) (by positivity)

-- A local disk suffices for the Taylor expansion. The formal identity also
-- rules out a zero of the denominator there, away from the centre.
theorem p593_l23 {z : ℂ} (hz : ‖z‖ < 1/2) :
    HasSum (fun n => coeffB n * z^n)
      (if z = 0 then 1 else z / (Complex.exp z - 1)) := by
  have hb := summableB hz
  have he := Chapter05.p292_l71 z
  have hp := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hb he.summable.norm
  rw [he.tsum_eq] at hp
  let S := ∑' n, coeffB n * z^n
  have key : S * Complex.exp z = S + z := by
    rw [show S * Complex.exp z = _ from hp]
    have single : (∑' n : ℕ, if n = 1 then z else 0) = z := by simp
    conv_rhs => rhs; rw [← single]
    unfold S
    rw [← Summable.tsum_add hb.of_norm (hasSum_ite_eq (1 : ℕ) z).summable]
    apply tsum_congr
    intro n
    calc
      _ = (∑ i ∈ range (n+1), coeffB i / ((n-i).factorial : ℂ)) * z^n := by
        rw [sum_mul]
        refine sum_congr rfl fun i hi => ?_
        have e := pow_add z i (n-i)
        rw [Nat.add_sub_of_le (mem_range_succ_iff.mp hi)] at e
        rw [e]; ring
      _ = _ := by
        rw [convolution]
        split_ifs with h
        · subst n; simp [add_mul]
        · simp
  split_ifs with h
  · subst z
    convert! hasSum_ite_eq 0 (1 : ℂ) using 1
    funext n; cases n <;> simp [coeffB]
  have e : S * (Complex.exp z - 1) = z := by rw [mul_sub, key]; ring
  have hn : Complex.exp z - 1 ≠ 0 := by intro hn; rw [hn, mul_zero] at e; exact h e.symm
  rw [← (eq_div_iff hn).mpr e]
  exact hb.of_norm.hasSum
abbrev LocalBernoulliExpansion := @p593_l23

theorem p593_l26_obstruction :
    (1 : ℕ) ≤ 1 ∧ (1 : ℕ) ≤ 2 ∧
    bernoulli 2 ≠ -1 / (2+1 : ℚ) * (Nat.choose 3 (1+1)) * bernoulli (2-1) := by
  norm_num [Nat.choose]
abbrev SingleSummandFails := @p593_l26_obstruction

theorem p593_l26_corrected (n : ℕ) (hn : 0 < n) :
    bernoulli 0 = 1 ∧ bernoulli n = -1 / (n+1 : ℚ) *
      ∑ i ∈ range n, ((n+1).choose i : ℚ) * bernoulli i := by
  have h := sum_bernoulli (n+1)
  rw [sum_range_succ, Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one,
    if_neg (by omega : n+1 ≠ 1)] at h
  refine ⟨bernoulli_zero, ?_⟩
  field_simp
  linarith
abbrev SummedBernoulliRecursion := @p593_l26_corrected

theorem problem_d_1_1_values :
    bernoulli 0 = 1 ∧ bernoulli 1 = -1/2 ∧ bernoulli 2 = 1/6 ∧
    bernoulli 3 = 0 ∧ bernoulli 4 = -1/30 := by norm_num [bernoulli]
abbrev FirstBernoulliValues := @problem_d_1_1_values

abbrev problem_d_1_1_odd := @bernoulli_eq_zero_of_odd
abbrev HigherOddVanish := @problem_d_1_1_odd

theorem p593_l32_obstruction : 0 < bernoulli (2*0) * bernoulli (2*1) := by
  norm_num
abbrev ZerothAndSecondHaveSameSign := @p593_l32_obstruction

theorem problem_d_1_1_sign {k : ℕ} (hk : 0 < k) :
    0 < (-1 : ℝ)^(k+1) * (bernoulli (2*k) : ℝ) := by
  have h := hasSum_zeta_nat hk.ne'
  have p := h.summable.tsum_pos (fun i => by positivity) 1 (by norm_num)
  rw [h.tsum_eq] at p
  by_contra! hn
  refine (not_le_of_gt p) (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
  convert! mul_nonpos_of_nonpos_of_nonneg hn
    (show 0 ≤ (2 : ℝ)^(2*k-1) * Real.pi^(2*k) by positivity) using 1
  ring
abbrev AlternatingEvenSigns := @problem_d_1_1_sign

theorem problem_d_1_1_hint :
    Function.Even (fun x : ℝ => x / (Real.exp x - 1) + x/2) := by
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have he : Real.exp x ≠ 1 := by simpa using hx
  have hm : Real.exp (-x) ≠ 1 := by simpa using hx
  have hp := (Real.exp_pos x).ne'
  dsimp
  field_simp [sub_ne_zero.mpr he, sub_ne_zero.mpr hm]
  rw [Real.exp_neg]
  field_simp
  ring
abbrev CenteredGeneratorIsEven := @problem_d_1_1_hint

theorem p593_l34_obstruction :
    (bernoulli 1 : ℂ) ≠ -(1 : ℂ) * riemannZeta (1 - 1) := by
  norm_num [riemannZeta_zero]
abbrev FirstZetaSignConflict := @p593_l34_obstruction

theorem p593_l34_corrected {n : ℕ} (hn : 1 < n) :
    (bernoulli n : ℂ) = -(n : ℂ) * riemannZeta (1 - n) := by
  obtain _ | k := n
  · omega
  rw [show (1 : ℂ) - (↑(k+1 : ℕ) : ℂ) = -k by push_cast; ring,
    riemannZeta_neg_nat_eq_bernoulli', ← bernoulli_eq_bernoulli'_of_ne_one hn.ne']
  push_cast
  have hk : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  field_simp [hk]
  <;> ring
abbrev ZetaAtNegativeIntegers := @p593_l34_corrected

end
end Zoerich.MathematicalAnalysis1.AppendixD
