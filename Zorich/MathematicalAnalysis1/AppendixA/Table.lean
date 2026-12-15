import Zorich.MathematicalAnalysis1.AppendixA.Growth
import Zorich.MathematicalAnalysis1.Chapter05.Higher
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace Zorich.MathematicalAnalysis1.AppendixA
noncomputable section
open Set Filter Topology Real
open Chapter03 (falling)

-- Table A.1. The general rows, including both missing cells, are Examples
-- 16–21 of §5.2. Problem 4 additionally asks for every row at the origin.
theorem p584_l51 (x : ℝ) (_hx : 0 < x) :
    2.7 < exp 1 ∧ exp 1 < 2.8 ∧ logb (exp 1) x = log x := by
  exact ⟨by linarith [exp_one_gt_d9], by linarith [exp_one_lt_d9], by simp [logb]⟩
abbrev BaseOfNaturalLogarithms := @p584_l51

theorem problem_a_4_4_base (n : ℕ) {a : ℝ} (ha : 0 < a) :
    iteratedDeriv n (fun y : ℝ => a^y) 0 = log a ^ n := by
  rw [Chapter05.example_5_2_16 n ha, rpow_zero, one_mul]
abbrev ExponentialBaseJetAtZero := @problem_a_4_4_base

theorem problem_a_4_4_exp (n : ℕ) : iteratedDeriv n exp 0 = 1 := by
  rw [Chapter05.example_5_2_17, exp_zero]
abbrev UnitExponentialJetAtZero := @problem_a_4_4_exp

theorem problem_a_4_4_sin (n : ℕ) :
    iteratedDeriv (2*n) sin 0 = 0 ∧ iteratedDeriv (2*n+1) sin 0 = (-1:ℝ)^n := by
  rw [Chapter05.example_5_2_18, Chapter05.example_5_2_18]
  push_cast
  rw [show 0+2*(n:ℝ)*π/2 = n*π by ring,
    show 0+(2*(n:ℝ)+1)*π/2 = n*π+π/2 by ring,
    sin_nat_mul_pi, sin_add_pi_div_two, cos_nat_mul_pi]
  exact ⟨rfl, rfl⟩
abbrev SineJetAtZero := @problem_a_4_4_sin

theorem problem_a_4_4_cos (n : ℕ) :
    iteratedDeriv (2*n) cos 0 = (-1:ℝ)^n ∧ iteratedDeriv (2*n+1) cos 0 = 0 := by
  rw [Chapter05.example_5_2_19, Chapter05.example_5_2_19]
  push_cast
  rw [show 0+2*(n:ℝ)*π/2 = n*π by ring,
    show 0+(2*(n:ℝ)+1)*π/2 = n*π+π/2 by ring,
    cos_nat_mul_pi, cos_add_pi_div_two, sin_nat_mul_pi, neg_zero]
  exact ⟨rfl, rfl⟩
abbrev CosineJetAtZero := @problem_a_4_4_cos

theorem problem_a_4_4_shift (n : ℕ) (α : ℝ) :
    iteratedDeriv n (fun x : ℝ => (1+x)^α) 0 = falling α n := by
  simpa using Chapter05.example_5_2_20 n α 1 0 (by norm_num)
abbrev ShiftedPowerJetAtZero := @problem_a_4_4_shift

-- The last row lives on x > 0. A negative exponent has no continuous
-- finite extension; assigning a value at zero cannot make it differentiable.
private lemma noFiniteLimit {f : ℝ → ℝ} (h : Tendsto f (𝓝[>] 0) atTop) (a : ℝ) :
    ¬ Tendsto f (𝓝[>] 0) (𝓝 a) := by
  intro l
  obtain ⟨_, hs, hl⟩ := ((h.eventually (eventually_ge_atTop (a+1))).and
    (l.eventually (gt_mem_nhds (show a < a+1 by linarith)))).exists
  exact (not_lt_of_ge hs) hl

theorem problem_a_4_4_power_obstruction {α : ℝ} (ha : α < 0) :
    Tendsto (fun x : ℝ => x^α) (𝓝[>] 0) atTop ∧
      ∀ c : ℝ, ¬ Tendsto (fun x : ℝ => x^α) (𝓝[>] 0) (𝓝 c) :=
  ⟨tendsto_rpow_neg_nhdsGT_zero ha, noFiniteLimit (tendsto_rpow_neg_nhdsGT_zero ha)⟩
abbrev NegativePowersHaveNoFiniteEndpoint := @problem_a_4_4_power_obstruction

-- For integral powers use the polynomial continuation on the entire line.
theorem problem_a_4_4_power_corrected (m n : ℕ) :
    iteratedDeriv n (fun x : ℝ => x^(m : ℝ)) 0 =
      if n = m then (m.factorial : ℝ) else 0 := by
  simp only [rpow_natCast]
  split_ifs with h <;> simpa [h] using (Chapter05.example_5_2_25_monomial m n 0).2
abbrev IntegralPowerContinuation := @problem_a_4_4_power_corrected

private lemma rightPowerFormula (α : ℝ) (n : ℕ) (h : (n:ℝ) < α) :
    ∀ x ∈ Ici (0:ℝ),
      iteratedDerivWithin n (fun z : ℝ => z^α) (Ici 0) x = falling α n * x^(α-n) := by
  induction n with
  | zero => simp [falling]
  | succ n ih =>
    rw [Nat.cast_succ] at h
    intro x hx
    have hd : HasDerivWithinAt
        (iteratedDerivWithin n (fun z : ℝ => z^α) (Ici 0))
        (falling α n * ((α-n)*x^(α-n-1))) (Ici 0) x :=
      (((hasDerivAt_rpow_const (x := x) (p := α-n) (Or.inr (by linarith))).const_mul
        (falling α n)).hasDerivWithinAt).congr_of_mem (ih (by linarith)) hx
    rw [iteratedDerivWithin_succ, hd.derivWithin (uniqueDiffOn_Ici _ _ hx), Nat.cast_succ]
    simp only [falling, Finset.prod_range_succ, sub_add_eq_sub_sub, mul_assoc]

theorem problem_a_4_4_power_right (α : ℝ) (n : ℕ) (h : (n:ℝ) < α) :
    iteratedDerivWithin n (fun x : ℝ => x^α) (Ici 0) 0 = 0 ∧
      ∀ j < n, HasDerivWithinAt
        (iteratedDerivWithin j (fun x : ℝ => x^α) (Ici 0)) 0 (Ici 0) 0 := by
  refine ⟨?_, fun j hj => ?_⟩
  · rw [rightPowerFormula α n h 0 (by simp), zero_rpow (sub_pos.mpr h).ne', mul_zero]
  · have h' : (j:ℝ)+1 ≤ n := by exact_mod_cast (show j+1 ≤ n from hj)
    have h₁ : 1 < α-(j:ℝ) := by linarith
    have hd := ((hasDerivAt_rpow_const (x := 0) (p := α-j) (Or.inr h₁.le)).const_mul
      (falling α j)).hasDerivWithinAt (s := Ici 0)
    rw [zero_rpow (sub_pos.mpr h₁).ne', mul_zero, mul_zero] at hd
    exact hd.congr_of_mem (rightPowerFormula α j (by linarith)) (by simp)
abbrev VanishingRightPowerJet := @problem_a_4_4_power_right

theorem problem_a_4_4_power_cutoff (α : ℝ) (n : ℕ) (h : (n:ℝ) < α) (h' : α < (n:ℝ)+1) :
    ¬ DifferentiableWithinAt ℝ
      (iteratedDerivWithin n (fun x : ℝ => x^α) (Ici 0)) (Ici 0) 0 := by
  let g := iteratedDerivWithin n (fun x : ℝ => x^α) (Ici 0)
  have pos : 0 < falling α n := by
    unfold falling
    apply Finset.prod_pos
    intro j hj
    exact sub_pos.mpr (lt_trans (Nat.cast_lt.mpr (Finset.mem_range.mp hj)) h)
  have unbounded : Tendsto (slope g 0) (𝓝[>] 0) atTop := by
    apply ((tendsto_rpow_neg_nhdsGT_zero (show α-(n:ℝ)-1 < 0 by linarith)).const_mul_atTop
      pos).congr'
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [slope_def_field, show g 0 = 0 from (problem_a_4_4_power_right α n h).1,
      show g x = _ from rightPowerFormula α n h x hx.le, sub_zero, sub_zero,
      rpow_sub_one hx.ne', mul_div_assoc]
  intro hd
  have d : DifferentiableWithinAt ℝ g (Ioi 0) 0 := hd.mono Ioi_subset_Ici_self
  exact noFiniteLimit unbounded _ ((hasDerivWithinAt_iff_tendsto_slope'
    (show (0:ℝ) ∉ Ioi 0 by simp)).mp d.hasDerivWithinAt)
abbrev FirstMissingRightPowerDerivative := @problem_a_4_4_power_cutoff

-- Problem 5. Example 1 already gives existence and uniqueness for (A.1).
theorem problem_a_4_5_rate (k t : ℝ) :
    HasDerivAt (fun u => exp (k*u)) (k*exp (k*t)) t := by
  simpa [mul_comm] using (((hasDerivAt_id' t).const_mul k).exp)
abbrev ScaledTimeExponentialRate := @problem_a_4_5_rate

theorem problem_a_4_5_double {k x₀ t : ℝ} {x : ℝ → ℝ} (ht : 0 ≤ t) (hi : x 0 = x₀)
    (h : ∀ u ∈ Icc 0 t, HasDerivAt x (k*x u) u) :
    x t = 2*x₀ ↔ x₀ = 0 ∨ (0 < k ∧ t = log 2/k) := by
  rw [Chapter05.p316_l32 ht h, hi]
  by_cases hx : x₀ = 0
  · simp [hx]
  rw [mul_comm 2 x₀, mul_right_inj' hx, or_iff_right hx]
  have e : exp (k*t) = 2 ↔ k*t = log 2 := by
    simpa only [exp_log (by norm_num : (0:ℝ) < 2)] using
      (exp_eq_exp (x := k*t) (y := log 2))
  rw [e]
  constructor
  · intro he
    have hk : 0 < k := by
      by_contra! hn
      exact (log_pos (by norm_num : (1:ℝ) < 2)).not_ge
        (he ▸ mul_nonpos_of_nonpos_of_nonneg hn ht : log 2 ≤ 0)
    exact ⟨hk, (eq_div_iff hk.ne').mpr ((mul_comm _ _).trans he)⟩
  · rintro ⟨hk, rfl⟩
    exact mul_div_cancel₀ _ hk.ne'
abbrev ForwardDoublingTime := @problem_a_4_5_double

end
end Zorich.MathematicalAnalysis1.AppendixA
