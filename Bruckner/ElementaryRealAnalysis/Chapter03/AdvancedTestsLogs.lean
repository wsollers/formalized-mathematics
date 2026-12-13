import Bruckner.ElementaryRealAnalysis.Chapter03.AdvancedTests
import Mathlib.Analysis.Asymptotics.Lemmas

/-! Exercises 3.6.15–16. The parameter `m` records the starting index, one or two. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Real Filter Advanced
open scoped Topology

namespace Advanced

noncomputable abbrev logOrder (m : ℕ) (a : ℕ → ℝ) (n : ℕ) :=
  log (1 / a n) / log ((n : ℝ) + m)

lemma shift_top (m : ℕ) : Tendsto (fun n : ℕ => (n : ℝ) + m) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (Nat.cast_nonneg _))
    (tendsto_natCast_atTop_atTop (R := ℝ))

lemma logOrder_rpow {x : ℝ} (hx : 0 < x) (y : ℝ) :
    log (1 / x ^ y) = -(y * log x) := by
  rw [one_div, log_inv, log_rpow hx]

end Advanced

theorem exercise_3_6_15 (m : ℕ) {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) :
    (1 < lower (logOrder m a) → ∃ s, OrderedSum a s) ∧
    ((∀ᶠ n in atTop, logOrder m a n ≤ 1) → ¬ ∃ s, OrderedSum a s) := by
  rw [nonneg_iff (fun n => (ha n).le)]
  have he := (shift_top m).eventually (eventually_gt_atTop 1)
  constructor
  · intro h
    obtain ⟨r, hr, hr'⟩ := EReal.exists_between_coe_real h
    have hr1 : 1 < r := by exact_mod_cast hr
    have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) + m) ^ r) := by
      simpa only [Nat.cast_add] using
        (summable_nat_add_iff m).mpr (Real.summable_one_div_nat_rpow.mpr hr1)
    apply compare_sum (fun n => (ha n).le) hs
    filter_upwards [he, below hr'] with n hn h'
    have hp : 0 < (n : ℝ) + m := zero_lt_one.trans hn
    have hl := (lt_div_iff₀ (log_pos hn)).mp h'
    rw [← log_rpow hp] at hl
    have hlt := (log_lt_log_iff (rpow_pos_of_pos hp r) (one_div_pos.mpr (ha n))).mp hl
    rw [le_div_iff₀ (rpow_pos_of_pos hp r), mul_comm]
    exact ((lt_div_iff₀ (ha n)).mp hlt).le
  · intro h hs
    have hd : ¬ Summable (fun n : ℕ => 1 / ((n : ℝ) + m)) := by
      intro h'
      apply Real.not_summable_one_div_natCast
      apply (summable_nat_add_iff m).mp
      simpa only [Nat.cast_add] using h'
    apply hd
    apply compare_sum (a := fun n : ℕ => 1 / ((n : ℝ) + m)) (fun n => by positivity) hs
    filter_upwards [he, h] with n hn h'
    have hp : 0 < (n : ℝ) + m := zero_lt_one.trans hn
    have hl := (div_le_iff₀ (log_pos hn)).mp h'
    rw [one_mul] at hl
    have hle := (log_le_log_iff (one_div_pos.mpr (ha n)) hp).mp hl
    rw [div_le_iff₀ hp, mul_comm]
    exact (div_le_iff₀ (ha n)).mp hle

abbrev LogarithmicOrderComparison := @exercise_3_6_15

namespace Advanced

lemma log_second_pos (n : ℕ) : 0 < log ((n : ℝ) + 2) := by
  exact log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])

lemma second_top : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop := by
  simpa using shift_top 2

end Advanced

theorem exercise_3_6_16_a {x : ℝ} (hx : 0 < x) :
    (∃ s, OrderedSum (fun n : ℕ => x ^ log ((n : ℝ) + 2)) s) ↔ x < exp (-1) := by
  let a (n : ℕ) := x ^ log ((n : ℝ) + 2)
  have ha (n : ℕ) : 0 < a n := rpow_pos_of_pos hx _
  have he (n : ℕ) : logOrder 2 a n = -log x := by
    simp only [logOrder, a, Nat.cast_ofNat, logOrder_rpow hx]
    have hn := log_second_pos n
    field_simp
  rw [← log_lt_iff_lt_exp hx]
  constructor
  · intro hs
    by_contra! h
    refine (exercise_3_6_15 2 ha).2 ?_ hs
    filter_upwards with n
    rw [he]
    linarith
  · intro h
    apply (exercise_3_6_15 2 ha).1
    have ht : Tendsto (logOrder 2 a) atTop (𝓝 (-log x)) := by
      rw [funext he]
      exact tendsto_const_nhds
    rw [lower_eq ht]
    exact_mod_cast (show 1 < -log x by linarith)

abbrev ExponentialOfLogThreshold := @exercise_3_6_16_a

theorem exercise_3_6_16_b {x : ℝ} (hx : 0 < x) :
    ¬ ∃ s, OrderedSum (fun n : ℕ => x ^ log (log ((n : ℝ) + 2))) s := by
  let a (n : ℕ) := x ^ log (log ((n : ℝ) + 2))
  have ha (n : ℕ) : 0 < a n := rpow_pos_of_pos hx _
  have ht : Tendsto (logOrder 2 a) atTop (𝓝 0) := by
    have ht' := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_log_atTop.comp second_top)).const_mul (-log x)
    rw [mul_zero] at ht'
    apply ht'.congr'
    filter_upwards with n
    simp only [Function.comp_apply, id_eq, logOrder, a, Nat.cast_ofNat, logOrder_rpow hx]
    ring
  exact (exercise_3_6_15 2 ha).2 (ht.eventually_le_const zero_lt_one)

abbrev ExponentialOfIteratedLogDiverges := @exercise_3_6_16_b

theorem exercise_3_6_16_c :
    ∃ s, OrderedSum (fun n : ℕ => log ((n : ℝ) + 2) ^ (-log ((n : ℝ) + 2))) s := by
  let a (n : ℕ) := log ((n : ℝ) + 2) ^ (-log ((n : ℝ) + 2))
  have ha (n : ℕ) : 0 < a n := rpow_pos_of_pos (log_second_pos n) _
  have ht : Tendsto (logOrder 2 a) atTop atTop := by
    apply (tendsto_log_atTop.comp (tendsto_log_atTop.comp second_top)).congr'
    filter_upwards with n
    have hn := log_second_pos n
    simp only [Function.comp_apply, logOrder, a, Nat.cast_ofNat, logOrder_rpow hn]
    field_simp
  apply (exercise_3_6_15 2 ha).1
  have h : lower (logOrder 2 a) = ⊤ := (EReal.tendsto_coe_nhds_top_iff.mpr ht).liminf_eq
  rw [h]
  exact EReal.coe_lt_top 1

abbrev LogToNegativeLogConverges := exercise_3_6_16_c

end Bruckner.ElementaryRealAnalysis.Chapter03
