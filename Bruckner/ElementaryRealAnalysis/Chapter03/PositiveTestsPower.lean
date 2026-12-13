import Bruckner.ElementaryRealAnalysis.Chapter03.PositiveTestsLog
import Mathlib.Analysis.SpecialFunctions.Stirling

/-! Exercise 3.6.3. The two left endpoints require ordered, not absolute, convergence. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter PositiveTest
open scoped Topology
noncomputable section

namespace PositiveTest

lemma next_log_le (n : ℕ) : Real.log (next n) ≤ next n :=
  (Real.log_le_sub_one_of_pos (zero_lt_one.trans (next_gt n))).trans (sub_le_self _ zero_le_one)

lemma abs_limit_obstruction {a : ℕ → ℝ} (h : ∀ᶠ n in atTop, 1 ≤ |a n|) : ¬ Conv a := by
  intro ha
  have hle := ge_of_tendsto (p162_l09 ha).abs h
  norm_num at hle

lemma abs_summable {a : ℕ → ℝ} (ha : Summable fun n => |a n|) : Conv a := by
  have h : Summable (fun n => ‖a n‖) := by simpa only [Real.norm_eq_abs] using ha
  exact of_summable h.of_norm

lemma alternating_log : Conv (fun n => (-1 : ℝ)^(n+2) / Real.log (next n)) := by
  have hm : Antitone (fun n => 1 / Real.log (next n)) := by
    intro m n h
    apply one_div_le_one_div_of_le (log_pos m)
    apply Real.log_le_log (zero_lt_one.trans (next_gt m))
    unfold next
    gcongr
  have hz : Tendsto (fun n => 1 / Real.log (next n)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp log_top
  simpa only [Conv, OrderedSum, definition_3_6, pow_add, neg_one_sq, mul_one, mul_one_div]
    using hm.tendsto_alternating_series_of_tendsto_zero hz

end PositiveTest

theorem exercise_3_6_3_a (x : ℝ) :
    Conv (fun n => x^(n+2) / Real.log (next n)) ↔ -1 ≤ x ∧ x < 1 := by
  constructor
  · intro h
    have hle : |x| ≤ 1 := by
      by_contra! hgt
      refine abs_limit_obstruction ?_ h
      have ht := (tendsto_pow_const_div_const_pow_of_one_lt 1 hgt).comp (tendsto_add_atTop_nat 2)
      filter_upwards [ht.eventually_le_const zero_lt_one] with n hn
      have hp := log_pos n
      simp only [Function.comp_apply, pow_one] at hn
      rw [abs_div, abs_pow, abs_of_pos hp, le_div_iff₀ hp, one_mul]
      exact (next_log_le n).trans ((div_le_one (pow_pos (zero_lt_one.trans hgt) _)).mp hn)
    refine ⟨(abs_le.mp hle).1, lt_of_le_of_ne (abs_le.mp hle).2 ?_⟩
    rintro rfl
    simp only [one_pow] at h
    exact next_harmonic (theorem_3_19
      (fun n => (one_div_pos.mpr (zero_lt_one.trans (next_gt n))).le)
      (fun n => one_div_le_one_div_of_le (log_pos n) (next_log_le n)) h)
  · rintro ⟨hx, hx'⟩
    rcases hx.eq_or_lt with h | h
    · rw [← h]
      exact alternating_log
    have hlt := abs_lt.mpr ⟨h, hx'⟩
    have hg := (summable_nat_add_iff 2).mpr (summable_geometric_of_lt_one (abs_nonneg x) hlt)
    apply abs_summable
    apply (conv_iff (fun n => abs_nonneg (x^(n+2) / Real.log (next n)))).mp
    refine p163_l39 ?_ (of_summable hg)
    filter_upwards [log_top.eventually_ge_atTop 1] with n hn
    refine ⟨abs_nonneg _, ?_⟩
    rw [abs_div, abs_pow, abs_of_pos (log_pos n)]
    exact div_le_self (pow_nonneg (abs_nonneg _) _) hn

abbrev PowerOverLogInterval := exercise_3_6_3_a

theorem exercise_3_6_3_b (x : ℝ) :
    Conv (fun n => Real.log (next n) * x^(n+2)) ↔ |x| < 1 := by
  constructor
  · intro h
    by_contra! hle
    refine abs_limit_obstruction ?_ h
    filter_upwards [log_top.eventually_ge_atTop 1] with n hn
    rw [abs_mul, abs_pow, abs_of_pos (log_pos n)]
    exact one_le_mul_of_one_le_of_one_le hn (one_le_pow₀ hle)
  · intro hx
    have hg : Summable (fun n : ℕ => next n * |x|^(n+2)) := by
      apply (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) * |x|^n) 2).mpr
      simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
        (show ‖|x|‖ < 1 by simpa [Real.norm_eq_abs] using hx)
    apply abs_summable
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) ?_ hg
    intro n
    rw [abs_mul, abs_pow, abs_of_pos (log_pos n)]
    exact mul_le_mul_of_nonneg_right (next_log_le n) (pow_nonneg (abs_nonneg _) _)

abbrev LogTimesPowerInterval := exercise_3_6_3_b

theorem exercise_3_6_3_c (x : ℝ) :
    Conv (fun n => Real.exp (-(index n) * x)) ↔ 0 < x := by
  rw [conv_iff (fun n => (Real.exp_pos (-(index n) * x)).le)]
  simpa only [index, Nat.cast_add, Nat.cast_one, mul_neg, neg_mul, neg_lt_zero] using
    (summable_nat_add_iff (f := fun n : ℕ => Real.exp (n * (-x))) 1).trans
      Real.summable_exp_nat_mul_iff

abbrev ExponentialSeriesInterval := exercise_3_6_3_c

namespace PositiveTest

def factorialPower (x : ℝ) (n : ℕ) : ℝ := index n ^ n * x^n / Nat.factorial n

def radius : ℝ := 1 / Real.exp 1

lemma radius_pos : 0 < radius := one_div_pos.mpr (Real.exp_pos _)

lemma fp_pos {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 < factorialPower x n := by
  have hp := index_pos n
  have hf : 0 < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  unfold factorialPower
  positivity

lemma fp_abs (x : ℝ) (n : ℕ) : |factorialPower x n| = factorialPower |x| n := by
  simp only [factorialPower, abs_div, abs_mul, abs_pow, abs_of_pos (index_pos n),
    Nat.abs_cast]

lemma fp_ratio {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ratio (factorialPower x) n = x * (1 + 1 / index n)^(n+1) := by
  have hp := index_pos n
  have hf : 0 < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have he : 1 + 1 / index n = index (n+1) / index n := by
    field_simp
    unfold index
    push_cast
    ring
  rw [he, div_pow, ratio, factorialPower, factorialPower, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ x, pow_succ (index n)]
  unfold index at *
  field_simp
  <;> ring

lemma fp_limit {x : ℝ} (hx : 0 < x) :
    Tendsto (ratio (factorialPower x)) atTop (𝓝 (x * Real.exp 1)) := by
  rw [funext (fp_ratio hx)]
  simpa only [Function.comp_def, index, Nat.cast_add, Nat.cast_one] using
    ((Real.tendsto_one_add_div_pow_exp 1).comp (tendsto_add_atTop_nat 1)).const_mul x

lemma fp_antitone : Antitone (factorialPower radius) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [← div_le_one (fp_pos radius_pos n)]
  change ratio (factorialPower radius) n ≤ 1
  rw [fp_ratio radius_pos]
  have hle : 1 + 1 / index n ≤ Real.exp (1 / index n) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  have he : Real.exp (1 / index n) ^ (n+1) = Real.exp 1 := by
    rw [← Real.exp_nat_mul, show ((n+1 : ℕ) : ℝ) = index n by simp [index],
      one_div, mul_inv_cancel₀ (index_pos _).ne']
  have h := pow_le_pow_left₀ (by have := index_pos n; positivity) hle (n+1)
  rw [he] at h
  rw [radius, one_div, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
  exact h

lemma fp_endpoint :
    Tendsto (factorialPower radius) atTop (𝓝 0) ∧ ¬ Conv (factorialPower radius) := by
  obtain ⟨c, hc, ht⟩ := Stirling.stirlingSeq_has_pos_limit_a
  have he (n : ℕ) :
      factorialPower radius n * Real.sqrt (index n) =
        Real.exp 1 / (Real.sqrt 2 * Stirling.stirlingSeq (n+1)) := by
    have hn := index_pos n
    have hf : 0 < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [Stirling.stirlingSeq, Nat.factorial_succ, Nat.cast_mul,
      show ((n+1 : ℕ) : ℝ) = index n by simp [index],
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), factorialPower, radius, div_pow,
      one_pow, div_pow, pow_succ (index n), pow_succ (Real.exp 1)]
    field_simp
    <;> ring
  have hlim : Tendsto (fun n => factorialPower radius n * Real.sqrt (index n))
      atTop (𝓝 (Real.exp 1 / (Real.sqrt 2 * c))) := by
    simp_rw [he]
    exact tendsto_const_nhds.div ((ht.comp (tendsto_add_atTop_nat 1)).const_mul _)
      (by positivity)
  constructor
  · refine (hlim.div_atTop (Real.tendsto_sqrt_atTop.comp index_top)).congr'
      (Eventually.of_forall fun n => ?_)
    exact mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (index_pos n)).ne'
  · refine theorem_3_24 (fp_pos radius_pos)
      (fun n => one_div_pos.mpr (Real.sqrt_pos.mpr (index_pos n))) ?_
      (show 0 < Real.exp 1 / (Real.sqrt 2 * c) by positivity) half
    simpa only [one_div, div_inv_eq_mul] using hlim

end PositiveTest

theorem exercise_3_6_3_d (x : ℝ) :
    Conv (factorialPower x) ↔ -radius ≤ x ∧ x < radius := by
  constructor
  · intro h
    have hle : |x| ≤ radius := by
      by_contra! hgt
      have hp := radius_pos.trans hgt
      have ht := (p169_l29 (fp_pos hp) (fp_limit hp)
        ((div_lt_iff₀ (Real.exp_pos 1)).mp hgt)).2.1
      refine abs_limit_obstruction ?_ h
      simp_rw [fp_abs]
      exact ht.eventually_ge_atTop 1
    refine ⟨(abs_le.mp hle).1, lt_of_le_of_ne (abs_le.mp hle).2 ?_⟩
    rintro rfl
    exact fp_endpoint.2 h
  · rintro ⟨hx, hx'⟩
    rcases hx.eq_or_lt with he | hlt
    · rw [← he]
      have he' : factorialPower (-radius) = fun n => (-1 : ℝ)^n * factorialPower radius n := by
        funext n
        unfold factorialPower
        rw [neg_pow]
        ring
      rw [he']
      exact fp_antitone.tendsto_alternating_series_of_tendsto_zero fp_endpoint.1
    by_cases hx0 : x = 0
    · subst x
      apply (theorem_3_11 _ 1).mpr
      have he : (fun k => factorialPower 0 (1+k)) = (fun _ => 0) := by
        funext k
        simp [factorialPower, zero_pow (show 1+k ≠ 0 by omega)]
      rw [he]
      exact of_summable summable_zero
    have hp := abs_pos.mpr hx0
    have hr : |x| * Real.exp 1 < 1 := (lt_div_iff₀ (Real.exp_pos 1)).mp
      (show |x| < radius from abs_lt.mpr ⟨hlt, hx'⟩)
    apply abs_summable
    simp_rw [fp_abs]
    exact (conv_iff (fun n => (fp_pos hp n).le)).mp
      (theorem_3_28 (fp_pos hp) (fp_limit hp) hr)

abbrev FactorialPowerInterval := exercise_3_6_3_d

theorem note_56_counterexample : (-2 : ℝ) < radius ∧ ¬ Conv (factorialPower (-2)) := by
  have h : radius < 1 := (div_lt_one (Real.exp_pos 1)).mpr
    (Real.one_lt_exp_iff.mpr zero_lt_one)
  rw [exercise_3_6_3_d]
  constructor
  · linarith [radius_pos]
  · rintro ⟨hl, _⟩
    linarith

abbrev NegativeArgumentRefutesOneSidedThreshold := note_56_counterexample

theorem note_56_corrected {x : ℝ} (hx : 0 ≤ x) :
    Conv (factorialPower x) ↔ x < radius := by
  rw [exercise_3_6_3_d, and_iff_right ((neg_nonpos.mpr radius_pos.le).trans hx)]

abbrev NonnegativeFactorialPowerThreshold := @note_56_corrected

end

end Bruckner.ElementaryRealAnalysis.Chapter03
