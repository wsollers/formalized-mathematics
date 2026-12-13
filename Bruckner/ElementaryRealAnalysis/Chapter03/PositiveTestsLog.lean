import Bruckner.ElementaryRealAnalysis.Chapter03.PositiveTestsRoot
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! Exercises 3.6.1, 3.6.2 and 3.6.4. For logarithms, `next n` starts at two. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter PositiveTest
open scoped Topology
noncomputable section

namespace PositiveTest

def next (n : ℕ) : ℝ := ((n+2 : ℕ) : ℝ)

lemma next_top : Tendsto next atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)

lemma next_gt (n : ℕ) : 1 < next n := by unfold next; exact_mod_cast Nat.succ_lt_succ (Nat.succ_pos n)

lemma log_pos (n : ℕ) : 0 < Real.log (next n) := Real.log_pos (next_gt n)

lemma log_top : Tendsto (fun n => Real.log (next n)) atTop atTop :=
  Real.tendsto_log_atTop.comp next_top

lemma next_power (p : ℝ) : Conv (fun n => 1 / next n ^ p) ↔ 1 < p := by
  rw [conv_iff (a := fun n => 1 / next n ^ p) (fun n => by unfold next; positivity)]
  exact (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)^p) 2).trans
    Real.summable_one_div_nat_rpow

lemma next_harmonic : ¬ Conv (fun n => 1 / next n) := by
  simpa only [Real.rpow_one, lt_self_iff_false, iff_false] using next_power 1

lemma log_bound (t : ℝ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ n in atTop, Real.log (next n) ^ t ≤ next n ^ s := by
  filter_upwards [next_top.eventually (isLittleO_log_rpow_rpow_atTop t hs).eventuallyLE]
    with n hn
  have hn' := zero_lt_one.trans (next_gt n)
  simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (log_pos n).le t),
    Real.norm_of_nonneg (Real.rpow_nonneg hn'.le s)] using hn

lemma scaled_harmonic {a : ℕ → ℝ} (ha : Conv a) {c : ℝ} (hc : 0 < c)
    (h : ∀ n, c * (1 / index n) ≤ a n) : False := by
  apply harmonic
  refine theorem_3_19 (fun n => (one_div_pos.mpr (index_pos n)).le) ?_ (scale ha c⁻¹)
  intro n
  rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
  exact h n

end PositiveTest

theorem exercise_3_6_2_a :
    ¬ Conv (fun n => index n * (index n+1) / (index n+2)^2) := by
  apply theorem_3_18
  intro h
  let f (x : ℝ) := (1+x) / (1+2*x)^2
  have hc : ContinuousAt f 0 := by unfold f; fun_prop (disch := norm_num)
  have ht : Tendsto (fun n => index n * (index n+1) / (index n+2)^2) atTop (𝓝 1) := by
    have hf := hc.tendsto.comp index_inv
    rw [show f 0 = 1 by norm_num [f]] at hf
    refine hf.congr' (Eventually.of_forall fun n => ?_)
    have := index_pos n
    simp only [f, Function.comp_apply]
    field_simp
  exact one_ne_zero (tendsto_nhds_unique ht h)

abbrev QuadraticQuotientDiverges := exercise_3_6_2_a

theorem exercise_3_6_2_b :
    ¬ Conv (fun n => 3 * index n * (index n+1) * (index n+2) /
      (index n ^ 3 * Real.sqrt (index n))) := by
  refine theorem_3_20 (c := fun n => 1 / Real.sqrt (index n)) (fun n => by positivity) ?_ half
  intro n
  have hp := index_pos n
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  calc
    index n ^ 3 = index n * index n * index n := by ring
    _ ≤ 3 * index n * (index n+1) * (index n+2) := by
      gcongr <;> linarith

abbrev CubicOverSevenHalvesDiverges := exercise_3_6_2_b

theorem exercise_3_6_2_e (t : ℝ) :
    Conv (fun n => 1 / (next n * Real.log (next n)^t)) ↔ 1 < t := by
  by_cases ht : 0 < t
  · let f (n : ℕ) : ℝ := 1 / ((n : ℝ) * Real.log n ^ t)
    have hnon : 0 ≤ᶠ[atTop] f := by
      filter_upwards [eventually_gt_atTop 1] with n hn
      have hx : (1 : ℝ) < n := by exact_mod_cast hn
      have hp := zero_lt_one.trans hx
      have hl := Real.log_pos hx
      change 0 ≤ f n
      unfold f
      positivity
    have hm : ∀ᶠ n in atTop, f (n+1) ≤ f n := by
      filter_upwards [eventually_gt_atTop 1] with n hn
      have hx : (1 : ℝ) < n := by exact_mod_cast hn
      have hy := Real.log_pos hx
      have hp := zero_lt_one.trans hx
      unfold f
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      exact mul_le_mul (le_add_of_nonneg_right zero_le_one)
        (Real.rpow_le_rpow hy.le (Real.log_le_log (by positivity)
          (le_add_of_nonneg_right zero_le_one)) ht.le) (by positivity) (by positivity)
    have he (n : ℕ) : (2 : ℝ)^n * f (2^n) =
        (Real.log 2 ^ t)⁻¹ * (1 / (n : ℝ)^t) := by
      unfold f
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.mul_rpow (Nat.cast_nonneg _)
        (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le]
      have hn : (2 : ℝ)^n ≠ 0 := by positivity
      rw [one_div, mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ hn, one_mul, one_div, mul_comm]
    have h := summable_condensed_iff_of_eventually_nonneg hnon hm
    simp_rw [he] at h
    have hne : (Real.log 2 ^ t)⁻¹ ≠ 0 :=
      inv_ne_zero (Real.rpow_pos_of_pos (Real.log_pos (by norm_num)) _).ne'
    rw [summable_mul_left_iff hne, Real.summable_one_div_nat_rpow] at h
    have hp (n : ℕ) : 0 ≤ f (n+2) := by
      change 0 ≤ 1 / (next n * Real.log (next n)^t)
      have hl := log_pos n
      have hx := zero_lt_one.trans (next_gt n)
      positivity
    exact (conv_iff hp).trans ((summable_nat_add_iff 2).trans h.symm)
  · have hle := le_of_not_gt ht
    refine iff_of_false (fun h => next_harmonic (p163_l39 ?_ h)) (by linarith)
    filter_upwards [log_top.eventually_ge_atTop 1] with n hn
    have hx := zero_lt_one.trans (next_gt n)
    have hl := log_pos n
    refine ⟨(one_div_pos.mpr hx).le, one_div_le_one_div_of_le (by positivity) ?_⟩
    exact mul_le_of_le_one_right hx.le (Real.rpow_le_one_of_one_le_of_nonpos hn hle)

abbrev LogarithmicHarmonicThreshold := exercise_3_6_2_e

theorem exercise_3_6_2_f (s t : ℝ) :
    Conv (fun n => 1 / (next n ^ s * Real.log (next n)^t)) ↔
      1 < s ∨ (s = 1 ∧ 1 < t) := by
  rcases lt_trichotomy s 1 with hs | rfl | hs
  · refine iff_of_false (fun h => next_harmonic (p163_l39 ?_ h)) (by simp [hs.ne, hs.not_gt])
    filter_upwards [log_bound t (sub_pos.mpr hs)] with n hn
    have hx := zero_lt_one.trans (next_gt n)
    have hl := log_pos n
    refine ⟨(one_div_pos.mpr hx).le, one_div_le_one_div_of_le (by positivity) ?_⟩
    calc
      _ ≤ next n ^ s * next n ^ (1-s) := mul_le_mul_of_nonneg_left hn (by positivity)
      _ = next n := by rw [← Real.rpow_add hx, show s + (1-s) = 1 by ring, Real.rpow_one]
  · simpa using exercise_3_6_2_e t
  · let q := (s+1)/2
    have hq : 1 < q := by unfold q; linarith
    have hqs : q < s := by unfold q; linarith
    refine iff_of_true (p163_l39 ?_ ((next_power q).mpr hq)) (Or.inl hs)
    filter_upwards [log_bound (-t) (sub_pos.mpr hqs)] with n hn
    have hx := zero_lt_one.trans (next_gt n)
    have hl := log_pos n
    refine ⟨by positivity, one_div_le_one_div_of_le (by positivity) ?_⟩
    rw [Real.rpow_neg hl.le, Real.rpow_sub hx, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul] at hn
    exact hn

abbrev PowerLogarithmThreshold := exercise_3_6_2_f

theorem exercise_3_6_2_c (s : ℝ) :
    Conv (fun n => 1 / (next n ^ s * Real.log (next n))) ↔ 1 < s := by
  simpa using exercise_3_6_2_f s 1

abbrev SingleLogarithmThreshold := exercise_3_6_2_c

theorem exercise_3_6_2_d {a : ℝ} (ha : 0 ≤ a) :
    Conv (fun n => a ^ (index n)⁻¹ - 1) ↔ a = 1 := by
  constructor
  · intro h
    rcases ha.eq_or_lt with rfl | hp
    · have hz (n : ℕ) : (0 : ℝ) ^ (index n)⁻¹ - 1 = -1 := by
        rw [Real.zero_rpow (inv_pos.mpr (index_pos n)).ne', zero_sub]
      simp_rw [hz] at h
      have hs := scale h (-1)
      simp only [neg_mul, one_mul, neg_neg] at hs
      exact (constant_diverges hs).elim
    rcases lt_trichotomy a 1 with hlt | he | hgt
    · have hl := Real.log_neg hp hlt
      apply False.elim
      refine scaled_harmonic (scale h (-1)) (c := a * (-Real.log a)) (mul_pos hp (neg_pos.mpr hl)) ?_
      intro n
      let x := Real.log a * (index n)⁻¹
      have hx : x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hl.le (inv_pos.mpr (index_pos n)).le
      have he : a ≤ Real.exp x := by
        apply (Real.log_le_iff_le_exp hp).mp
        unfold x
        simpa only [mul_one] using mul_le_mul_of_nonpos_left
          (inv_le_one_of_one_le₀ (index_one n)) hl.le
      have hb := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hb
      rw [Real.rpow_def_of_pos hp, one_div]
      change _ ≤ -1 * (Real.exp x - 1)
      calc
        _ = a * (-x) := by unfold x; ring
        _ ≤ Real.exp x * (-x) := mul_le_mul_of_nonneg_right he (neg_nonneg.mpr hx)
        _ ≤ _ := by linarith
    · exact he
    · apply False.elim
      refine scaled_harmonic h (Real.log_pos hgt) ?_
      intro n
      rw [Real.rpow_def_of_pos hp, one_div]
      linarith [Real.add_one_le_exp (Real.log a * (index n)⁻¹)]
  · rintro rfl
    simp only [Real.one_rpow, sub_self]
    exact of_summable summable_zero

abbrev RootIncrementThreshold := @exercise_3_6_2_d

theorem exercise_3_6_2_g :
    Conv (fun n => (1 - 1 / index n)^((n+1)^2)) := by
  have ht : Tendsto (fun n => (1 - 1 / index n)^(n+1)) atTop (𝓝 (Real.exp (-1))) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, index, neg_div, sub_eq_add_neg]
      using (Real.tendsto_one_add_div_pow_exp (-1)).comp (tendsto_add_atTop_nat 1)
  have he : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  obtain ⟨r, hr, hr'⟩ := exists_between he
  have hg : Summable (fun n : ℕ => r^(n+1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one
      ((Real.exp_pos _).trans hr).le hr')
  refine p163_l39 ?_ (of_summable hg)
  filter_upwards [ht.eventually_le_const hr] with n hn
  have hx := sub_nonneg.mpr ((div_le_one (index_pos n)).mpr (index_one n))
  rw [sq (n+1), pow_mul]
  exact ⟨by positivity, pow_le_pow_left₀ (pow_nonneg hx _) hn _⟩

abbrev QuadraticExponentConverges := exercise_3_6_2_g

theorem exercise_3_6_1 :
    (∀ a : ℕ → ℝ, Tendsto (fun n => index n ^ 2 * a n) atTop (𝓝 0) →
      Conv a ∧ Conv (fun n => |a n|)) ∧
    ∃ a b : ℕ → ℝ, (∀ n, 0 < a n ∧ 0 < b n) ∧
      Tendsto (fun n => index n * a n) atTop (𝓝 0) ∧
      Tendsto (fun n => index n * b n) atTop (𝓝 0) ∧ Conv a ∧ ¬ Conv b := by
  constructor
  · intro a ha
    have hs : Conv (fun n => |a n|) := by
      refine p163_l39 ?_ square
      filter_upwards [ha.abs.eventually_le_const (show |(0 : ℝ)| < 1 by norm_num)] with n hn
      rw [abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm] at hn
      exact ⟨abs_nonneg _, (le_div_iff₀ (pow_pos (index_pos n) 2)).mpr hn⟩
    have h := (conv_iff (fun n => abs_nonneg (a n))).mp hs
    have hn : Summable (fun n => ‖a n‖) := by simpa only [Real.norm_eq_abs] using h
    exact ⟨of_summable hn.of_norm, hs⟩
  · refine ⟨fun n => 1 / index n ^ 2, fun n => 1 / (next n * Real.log (next n)),
      fun n => by
        have hx := index_pos n
        have hy := zero_lt_one.trans (next_gt n)
        have hl := log_pos n
        constructor <;> positivity, ?_, ?_, square, ?_⟩
    · refine index_inv.congr' (Eventually.of_forall fun n => ?_)
      have := index_pos n
      field_simp
    · have ht := tendsto_inv_atTop_zero.comp log_top
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht ?_ ?_
      · intro n
        have hx := index_pos n
        have hy := zero_lt_one.trans (next_gt n)
        have hl := log_pos n
        positivity
      · intro n
        have hy := zero_lt_one.trans (next_gt n)
        have hl := log_pos n
        simp only [Function.comp_apply]
        field_simp
        unfold index next
        push_cast
        linarith
    · simpa only [Real.rpow_one, lt_self_iff_false, iff_false] using exercise_3_6_2_c 1

abbrev QuadraticAndLinearDecayTests := exercise_3_6_1

theorem exercise_3_6_4 :
    (∀ (a : ℕ → ℝ) (l : ℝ), (∀ n, 0 < a n) → 0 < l →
      Tendsto (fun n => index n * a n) atTop (𝓝 l) → ¬ Conv a) ∧
    ∃ a b : ℕ → ℝ, (∀ n, 0 < a n ∧ 0 < b n) ∧
      Tendsto (fun n => index n * a n) atTop (𝓝 0) ∧
      Tendsto (fun n => index n * b n) atTop (𝓝 0) ∧ Conv a ∧ ¬ Conv b := by
  refine ⟨?_, exercise_3_6_1.2⟩
  intro a l ha hl h
  refine theorem_3_24 ha (fun n => one_div_pos.mpr (index_pos n)) ?_ hl harmonic
  simpa only [one_div, div_inv_eq_mul, mul_comm] using h

abbrev LinearDecayPositiveOrZero := exercise_3_6_4

end

end Bruckner.ElementaryRealAnalysis.Chapter03
