import Bruckner.ElementaryRealAnalysis.Chapter03.SeriesProductPowers
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.Harmonic.Defs

/-! Exercises 3.8.1–3.8.4. Exercise 3.8.5 and the estimates used here for the
alternating harmonic product are in `SeriesProductPowers`. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset
open scoped Topology

theorem exercise_3_8_1_coefficients (a : ℕ → ℝ) (x : ℝ) :
    FormalProduct (fun n => a n * x ^ n) (fun n => x ^ n) =
      fun k => (∑ i ∈ range (k + 1), a i) * x ^ k := by
  simpa only [one_mul, FormalProduct, definition_3_51, mul_one] using
    p205_l76 a (fun _ => 1) x

abbrev GeometricProductTakesCoefficientPrefixes := exercise_3_8_1_coefficients

theorem exercise_3_8_1 {a : ℕ → ℝ} {x s : ℝ} (ha : OrderedSum (fun n => a n * x ^ n) s) :
    (OrderedSum (fun n => x ^ n) (1 / (1 - x)) ∧
      OrderedSum (fun k => (∑ i ∈ range (k + 1), a i) * x ^ k) (1 / (1 - x) * s)) ↔
        |x| < 1 := by
  constructor
  · exact fun h => tendsto_pow_atTop_nhds_zero_iff.mp (p149_l27 h.1)
  · intro hx
    have hg : HasSum (fun n : ℕ => x ^ n) (1 / (1 - x)) := by
      rw [one_div]
      exact hasSum_geometric_of_abs_lt_one hx
    refine ⟨hg.tendsto_sum_nat, ?_⟩
    rw [← exercise_3_8_1_coefficients, mul_comm _ s]
    exact p208_l18 ha hg.tendsto_sum_nat (Or.inr hg.summable)

abbrev GeometricFactorAndPrefixSeriesDomain := @exercise_3_8_1

/-- Outside the geometric series' domain the displayed identity may still
make sense for particular coefficients, if both displayed series converge. -/
theorem exercise_3_8_1_general {a : ℕ → ℝ} {x s t : ℝ} (hx : x ≠ 1)
    (ha : OrderedSum (fun n => a n * x ^ n) s)
    (hb : OrderedSum (fun k => (∑ i ∈ range (k + 1), a i) * x ^ k) t) :
    t = 1 / (1 - x) * s := by
  let P (n : ℕ) := ∑ i ∈ range n, a i
  let A (n : ℕ) := ∑ i ∈ range n, a i * x ^ i
  let B (n : ℕ) := ∑ i ∈ range n, P (i + 1) * x ^ i
  have stepA (n) : A (n + 1) = A n + a n * x ^ n := sum_range_succ _ _
  have stepB (n) : B (n + 1) = B n + P (n + 1) * x ^ n := sum_range_succ _ _
  have stepP (n) : P (n + 1) = P n + a n := sum_range_succ _ _
  have hrec (n : ℕ) : A (n + 1) = B (n + 1) - x * B n := by
    induction n with
    | zero => simp [A, B, P]
    | succ n ih =>
      rw [stepA (n + 1), ih, stepB (n + 1), stepP (n + 1), stepB n, pow_succ x n]
      ring
  have ht : Tendsto B atTop (𝓝 t) := hb
  have hs : Tendsto (fun n => A (n + 1)) atTop (𝓝 (t - x * t)) :=
    (((p143_l06 _ t).mp hb).sub (ht.const_mul x)).congr (fun n => (hrec n).symm)
  rw [tendsto_nhds_unique ((p143_l06 _ s).mp ha) hs, ← one_sub_mul, ← mul_assoc,
    one_div, inv_mul_cancel₀ (sub_ne_zero.mpr hx.symm), one_mul]

abbrev PrefixSeriesIdentityWhenBothConverge := @exercise_3_8_1_general

theorem exercise_3_8_2_corrected (x s : ℝ) :
    OrderedSum (fun k => ((k : ℝ) + 1) * x ^ k) s ↔
      |x| < 1 ∧ s = 1 / (1 - x) ^ 2 := by
  have hv (hx : |x| < 1) : OrderedSum (fun k => ((k : ℝ) + 1) * x ^ k) (1 / (1 - x) ^ 2) := by
    have hg : OrderedSum (fun n => (1 : ℝ) * x ^ n) (1 / (1 - x)) := by
      simpa only [one_mul, one_div] using (hasSum_geometric_of_abs_lt_one hx).tendsto_sum_nat
    have h := ((exercise_3_8_1 (a := fun _ => 1) hg).mpr hx).2
    rw [div_mul_div_comm, one_mul, ← pow_two] at h
    simpa only [sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one] using h
  constructor
  · intro h
    have ht : Tendsto (fun k : ℕ => x ^ k) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      refine squeeze_zero (fun _ => abs_nonneg _) (fun k => ?_)
        ((tendsto_zero_iff_abs_tendsto_zero _).mp (p149_l27 h))
      simp only [Function.comp_apply]
      rw [abs_mul, abs_of_pos (show 0 < (k : ℝ) + 1 by positivity)]
      exact le_mul_of_one_le_left (abs_nonneg _) (by simp)
    have hx := tendsto_pow_atTop_nhds_zero_iff.mp ht
    exact ⟨hx, theorem_3_7 h (hv hx)⟩
  · rintro ⟨hx, rfl⟩
    exact hv hx

abbrev GeometricSquareSeriesValueAndDomain := exercise_3_8_2_corrected

theorem exercise_3_8_2_valid (x : ℝ) :
    OrderedSum (fun k => ((k : ℝ) + 1) * x ^ k) ((1 - x) ^ 2) ↔ x = 0 := by
  rw [exercise_3_8_2_corrected]
  constructor
  · rintro ⟨hx, he⟩
    have hpos := sub_pos.mpr (abs_lt.mp hx).2
    have hsq : ((1 - x) ^ 2) ^ 2 = (1 : ℝ) ^ 2 := by
      rw [pow_two, one_pow]
      exact (eq_div_iff (by positivity)).mp he
    have h1 := (sq_eq_sq₀ (sq_nonneg _) zero_le_one).mp hsq
    have h2 := (sq_eq_sq₀ hpos.le zero_le_one).mp (show (1 - x) ^ 2 = 1 ^ 2 by simpa using h1)
    linarith
  · rintro rfl
    norm_num

abbrev PrintedGeometricSquareOnlyAtZero := exercise_3_8_2_valid

theorem exercise_3_8_2_counterexample :
    OrderedSum (fun k => ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k) 4 ∧
      ¬ OrderedSum (fun k => ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k) ((1 - 1 / 2) ^ 2) := by
  rw [exercise_3_8_2_corrected, exercise_3_8_2_valid]
  norm_num

abbrev HalfRatioRefutesPrintedGeometricSquare := exercise_3_8_2_counterexample

open SeriesProduct

private theorem alt_one_eq :
    alt 1 = (fun n : ℕ => (-1 : ℝ) ^ n / ((n : ℝ) + 1)) := by
  funext n
  rw [alt, weight, Real.rpow_one, ← div_eq_mul_one_div]

theorem exercise_3_8_3_premise :
    OrderedSum (fun n => (-1 : ℝ) ^ n / ((n : ℝ) + 1)) (Real.log 2) := by
  obtain ⟨s, hs⟩ := alt_sum (p := 1) zero_lt_one
  have ha : OrderedSum (fun n => (-1 : ℝ) ^ n / ((n : ℝ) + 1)) s := by rwa [alt_one_eq] at hs
  have ht : Tendsto (fun x : ℝ => x) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hab := (Real.tendsto_tsum_powerSeries_nhdsWithin_lt ha).mul ht
  rw [mul_one] at hab
  have hl : Tendsto (fun x : ℝ => Real.log (1 + x)) (𝓝[<] 1) (𝓝 s) := by
    refine hab.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 1 by norm_num)] with x hx
    have hlog := (Real.hasSum_pow_div_log_of_abs_lt_one
      (x := -x) (by rw [abs_neg, abs_lt]; exact hx)).neg
    rw [neg_neg, sub_neg_eq_add] at hlog
    change (∑' n : ℕ, (-1 : ℝ) ^ n / ((n : ℝ) + 1) * x ^ n) * x = Real.log (1 + x)
    rw [← hlog.tsum_eq, ← tsum_mul_right]
    refine tsum_congr fun n => ?_
    rw [pow_succ, neg_eq_neg_one_mul x, mul_pow]
    ring
  have hl' : Tendsto (fun x : ℝ => Real.log (1 + x)) (𝓝[<] 1) (𝓝 (Real.log 2)) := by
    simpa only [one_add_one_eq_two] using (ht.const_add 1).log (by norm_num)
  rwa [← tendsto_nhds_unique hl hl']

abbrev AlternatingHarmonicValueForProduct := exercise_3_8_3_premise

abbrev exercise_3_8_3_sigma (k : ℕ) : ℝ := harmonic (k + 1)

abbrev HarmonicCoefficientPrefix := exercise_3_8_3_sigma

namespace SeriesProduct

theorem harmonic_diagonal (k : ℕ) :
    FormalProduct (weight 1) (weight 1) k =
      (HarmonicCoefficientPrefix k + HarmonicCoefficientPrefix k) / ((k : ℝ) + 2) := by
  have hs : (∑ i ∈ range (k + 1), weight 1 i) = HarmonicCoefficientPrefix k := by
    simp only [weight, Real.rpow_one, one_div, HarmonicCoefficientPrefix, exercise_3_8_3_sigma,
      harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Rat.cast_add, Rat.cast_one,
      Nat.cast_add, Nat.cast_one]
  have hr : (∑ i ∈ range (k + 1), weight 1 (k - i)) = HarmonicCoefficientPrefix k := by
    simpa only [Nat.add_sub_cancel] using (sum_range_reflect (weight 1) (k + 1)).trans hs
  calc
    FormalProduct (weight 1) (weight 1) k =
        ∑ i ∈ range (k + 1), (weight 1 i + weight 1 (k - i)) / ((k : ℝ) + 2) := by
      unfold FormalProduct definition_3_51
      refine sum_congr rfl fun i hi => ?_
      have hik : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
      simp only [weight, Real.rpow_one]
      field_simp
      rw [Nat.cast_sub hik]
      ring
    _ = _ := by rw [← Finset.sum_div, sum_add_distrib, hs, hr]

end SeriesProduct

theorem exercise_3_8_3 :
    OrderedSum (fun k => (-1 : ℝ) ^ k * HarmonicCoefficientPrefix k / ((k : ℝ) + 2))
      (Real.log 2 ^ 2 / 2) := by
  have h : OrderedSum (alt 1) (Real.log 2) := by
    rw [alt_one_eq]
    exact exercise_3_8_3_premise
  have hp := alt_product_sum zero_lt_one zero_lt_one (by norm_num) h h
  have he : (fun k => 1 / 2 * FormalProduct (alt 1) (alt 1) k) =
      fun k => (-1 : ℝ) ^ k * HarmonicCoefficientPrefix k / ((k : ℝ) + 2) := by
    funext k
    rw [alt_product, harmonic_diagonal]
    ring
  have hhalf := theorem_3_9 hp (1 / 2)
  rw [he, show (1 / 2 : ℝ) * (Real.log 2 * Real.log 2) = Real.log 2 ^ 2 / 2 by ring] at hhalf
  exact hhalf

abbrev AlternatingHarmonicPrefixSeries := exercise_3_8_3

theorem exercise_3_8_4_coefficients (x y : ℝ) :
    FormalProduct (fun n => x ^ n / n.factorial) (fun n => y ^ n / n.factorial) =
      fun n => (x + y) ^ n / n.factorial := by
  funext n
  unfold FormalProduct definition_3_51
  rw [add_pow, Finset.sum_div]
  refine sum_congr rfl fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  have hfac (m : ℕ) : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hchoose : (n.choose i : ℝ) * i.factorial * (n - i).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero (hfac _) (hfac _)) (hfac _), ← hchoose]
  ring

abbrev ExponentialProductBinomialCoefficients := exercise_3_8_4_coefficients

theorem exercise_3_8_4 (x y : ℝ) :
    (∑' n : ℕ, (x + y) ^ n / n.factorial) =
      (∑' n : ℕ, x ^ n / n.factorial) * (∑' n : ℕ, y ^ n / n.factorial) ∧
    Real.exp (x + y) = Real.exp x * Real.exp y := by
  have hp := (theorem_3_52 (Real.summable_pow_div_factorial x)
    (Real.summable_pow_div_factorial y)).2
  rw [exercise_3_8_4_coefficients] at hp
  have he := theorem_3_7 (Real.summable_pow_div_factorial (x + y)).hasSum.tendsto_sum_nat hp
  refine ⟨he, ?_⟩
  have hexp (z : ℝ) : Real.exp z = ∑' n : ℕ, z ^ n / n.factorial := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp z).tsum_eq.symm
  rw [hexp, hexp, hexp]
  exact he

abbrev ExponentialAdditionBySeriesMultiplication := exercise_3_8_4

end Bruckner.ElementaryRealAnalysis.Chapter03
