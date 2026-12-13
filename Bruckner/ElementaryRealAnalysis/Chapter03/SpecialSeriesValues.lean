import Bruckner.ElementaryRealAnalysis.Chapter03.SpecialSeries
import Bruckner.ElementaryRealAnalysis.Chapter03.FiniteProducts
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.LinearCombination

/-! §3.4, Exercises 11–21: values and divergence by comparison. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset
open scoped Topology

private theorem scaledGeometric (a r : ℝ) (hr : |r| < 1) :
    OrderedSum (fun k => a * r ^ k) (a * (1 / (1 - r))) := by
  exact theorem_3_9 ((p146_l47 r _).mpr ⟨hr, rfl⟩) a

theorem exercise_3_4_11 :
    let d := fun n : ℕ => Fin.ofNat 10 (n % 5 + 1)
    OrderedSum (fun k => (12345 / 100000 : ℝ) * (1 / 100000) ^ k) (Real.ofDigits d) ∧
      Real.ofDigits d = 12345 / 99999 := by
  let d := fun n : ℕ => Fin.ofNat 10 (n % 5 + 1)
  have hd : (fun n => d (n + 5)) = d := by
    funext n
    simp [d]
  have he : Real.ofDigits d = 12345 / 99999 := by
    have h := Real.ofDigits_eq_sum_add_ofDigits d 5
    rw [hd] at h
    norm_num [sum_range_succ, Real.ofDigitsTerm, show (d 0).val = 1 by rfl,
      show (d 1).val = 2 by rfl, show (d 2).val = 3 by rfl, show (d 3).val = 4 by rfl,
      show (d 4).val = 5 by rfl] at h
    linarith
  refine ⟨?_, he⟩
  rw [he]
  convert scaledGeometric (12345 / 100000) (1 / 100000) (by norm_num) using 1
  norm_num

abbrev RepeatingFiveDigitBlock := exercise_3_4_11

theorem exercise_3_4_12 (P r : ℝ) (hr : 0 < r) :
    OrderedSum (fun k => P / (1 + r) ^ (k + 1)) (P / r) ∧
      ∀ V : ℝ, V = (P + V) / (1 + r) ↔ V = P / r := by
  have hd : 0 < 1 + r := by positivity
  constructor
  · unfold OrderedSum definition_3_6
    simp_rw [exercise_3_2_18 P r hr.ne' hd.ne']
    have ht := (tendsto_pow_atTop_atTop_of_one_lt
      (show 1 < 1 + r by linarith)).const_div_atTop 1
    simpa only [sub_zero, mul_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub ht).const_mul (P / r)
  · intro V
    rw [eq_div_iff hd.ne', eq_div_iff hr.ne']
    constructor <;> intro h <;> linarith

abbrev PerpetuityByAnnuitiesAndOneYearBalance := exercise_3_4_12

theorem exercise_3_4_13 :
    (∀ d : ℝ, d - 60 * (d / 100 + (d / 4) / 100) = d / 4) ∧
    OrderedSum (fun k => (1 / 4 : ℝ) ^ k + (1 / 4 : ℝ) ^ (k + 1)) (5 / 3) ∧
    (100 : ℝ) * (1 / 60) = 5 / 3 := by
  refine ⟨fun d => by ring, ?_, by norm_num⟩
  have he : (fun k : ℕ => (1 / 4 : ℝ) ^ k + (1 / 4 : ℝ) ^ (k + 1)) =
      fun k => (5 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := by
    funext k
    rw [pow_succ]
    ring
  rw [he]
  convert scaledGeometric (5 / 4) (1 / 4) (by norm_num) using 1
  norm_num

abbrev ShuttleFlightDistanceByRoundsAndTime := exercise_3_4_13

theorem exercise_3_4_14 :
    OrderedSum (fun k => ((1 / 2 : ℝ) ^ (k + 1)) ^ 2) (1 / 3) := by
  have he : (fun k : ℕ => ((1 / 2 : ℝ) ^ (k + 1)) ^ 2) =
      fun k => (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := by
    funext k
    rw [← pow_mul, Nat.mul_comm, pow_mul, pow_succ']
    norm_num
  rw [he]
  convert scaledGeometric (1 / 4) (1 / 4) (by norm_num) using 1
  norm_num

abbrev BlackQuarterSquaresAreaFraction := exercise_3_4_14

theorem note_3_4_15 (n : ℕ) :
    ∑ k ∈ range n, Real.log (((k : ℝ) + 2) / (k + 1)) = Real.log (n + 1 : ℝ) := by
  let f (k : ℕ) := Real.log ((k : ℝ) + 1)
  calc
    _ = ∑ k ∈ range n, (f (k + 1) - f k) := by
      refine sum_congr rfl fun k _ => ?_
      rw [Real.log_div (by positivity) (by positivity)]
      simp only [f, Nat.cast_succ, add_assoc, one_add_one_eq_two]
    _ = _ := by rw [sum_range_sub]; simp [f]

abbrev TelescopeLogarithmicRatios := note_3_4_15

theorem exercise_3_4_15 :
    Tendsto (fun n => ∑ k ∈ range n, Real.log (((k : ℝ) + 2) / (k + 1))) atTop atTop := by
  simp_rw [note_3_4_15]
  exact Real.tendsto_log_atTop.comp
    (show Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop from
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)

abbrev LogarithmicRatiosDiverge := exercise_3_4_15

theorem note_3_4_16 {r : ℝ} (hr : 1 < r) :
    1 / (r - 1) - 1 / (r + 1) = 2 / (r ^ 2 - 1) := by
  have h₁ := sub_pos.mpr hr
  have h₂ : 0 < r + 1 := by linarith
  rw [show r ^ 2 - 1 = (r - 1) * (r + 1) by ring]
  field_simp
  <;> ring

abbrev DifferenceOfReciprocalsAtNeighbors := @note_3_4_16

private theorem vanishingDyadicTail {r : ℝ} (hr : 1 < r) :
    Tendsto (fun k : ℕ => (2 : ℝ) ^ k / (r ^ (2 ^ k : ℕ) - 1)) atTop (𝓝 0) := by
  have h₀ : Tendsto (fun n : ℕ => (n : ℝ) / r ^ n) atTop (𝓝 0) := by
    simpa only [pow_one] using tendsto_pow_const_div_const_pow_of_one_lt 1 hr
  have h₁ := (tendsto_pow_atTop_atTop_of_one_lt hr).const_div_atTop 1
  have h₂ : Tendsto (fun n : ℕ => 1 - 1 / r ^ n) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h₁
  have h₃ : Tendsto (fun n : ℕ => (n : ℝ) / (r ^ n - 1)) atTop (𝓝 0) := by
    have h := h₀.div h₂ one_ne_zero
    rw [zero_div] at h
    apply h.congr
    intro n
    have hn : r ^ n ≠ 0 := pow_ne_zero n (by linarith)
    rw [show 1 - 1 / r ^ n = (r ^ n - 1) / r ^ n by
      rw [← div_sub_div_same, div_self hn], div_div_div_cancel_right₀ hn]
  simpa only [Function.comp_def, Nat.cast_pow, Nat.cast_ofNat] using
    h₃.comp (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2 : ℕ) by decide))

theorem exercise_3_4_16 {r : ℝ} (hr : 1 < r) :
    OrderedSum (fun k => (2 : ℝ) ^ k / (r ^ (2 ^ k : ℕ) + 1)) (1 / (r - 1)) := by
  let f (k : ℕ) := (2 : ℝ) ^ k / (r ^ (2 ^ k : ℕ) - 1)
  have step (k : ℕ) : (2 : ℝ) ^ k / (r ^ (2 ^ k : ℕ) + 1) = f k - f (k + 1) := by
    have h := note_3_4_16 (one_lt_pow₀ hr (by positivity : (2 : ℕ) ^ k ≠ 0))
    unfold f
    rw [pow_succ (2 : ℝ), pow_succ (2 : ℕ), pow_mul]
    linear_combination -(2 : ℝ) ^ k * h
  unfold OrderedSum definition_3_6
  simp_rw [step, sum_range_sub']
  have h : Tendsto f atTop (𝓝 0) := vanishingDyadicTail hr
  have hf : f 0 = 1 / (r - 1) := by simp [f]
  simpa only [hf, sub_zero] using (tendsto_const_nhds (x := f 0)).sub h

abbrev SumAlongSuccessiveSquarings := @exercise_3_4_16

theorem exercise_3_4_17 :
    OrderedSum (fun k => 2 * (1 / Real.sqrt 2) ^ k) (4 + 2 * Real.sqrt 2) := by
  have hs : 1 < Real.sqrt 2 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one (by norm_num : (1 : ℝ) < 2)
  have hp : 0 < Real.sqrt 2 := by positivity
  have hr : |1 / Real.sqrt 2| < 1 := by
    rw [abs_of_pos (by positivity), one_div]
    exact inv_lt_one_of_one_lt₀ hs
  have he : (4 + 2 * Real.sqrt 2) = 2 * (1 / (1 - 1 / Real.sqrt 2)) := by
    rw [mul_one_div, eq_div_iff (sub_pos.mpr (lt_of_le_of_lt (le_abs_self _) hr)).ne']
    field_simp
    <;> nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [he]
  exact scaledGeometric _ _ hr

abbrev SumWithInverseSquareRootRatio := exercise_3_4_17

private theorem shiftedAtTop (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ => (n : ℝ) + c) atTop atTop := by
  exact tendsto_atTop_mono (fun _ => le_add_of_nonneg_right hc) tendsto_natCast_atTop_atTop

theorem exercise_3_4_18 :
    OrderedSum (fun k => 1 / (((k : ℝ) + 1) * (k + 3) * (k + 5))) (11 / 96) := by
  unfold OrderedSum definition_3_6
  simp_rw [exercise_3_2_15]
  have h₁ := ((shiftedAtTop 1 (by norm_num)).atTop_mul_atTop₀
    (shiftedAtTop 3 (by norm_num))).const_div_atTop 1
  have h₂ := ((shiftedAtTop 2 (by norm_num)).atTop_mul_atTop₀
    (shiftedAtTop 4 (by norm_num))).const_div_atTop 1
  convert (((tendsto_const_nhds (x := (1 / 3 + 1 / 8 : ℝ))).sub h₁).sub h₂).div_const 4 using 1
  norm_num

abbrev StepTwoReciprocalTripleSeries := exercise_3_4_18

theorem exercise_3_4_19 (a b r : ℝ) :
    OrderedSum (fun k => (a * r + b) / ((k + 1 : ℝ) * (k + 2) * (k + 3))) ((a * r + b) / 4) := by
  unfold OrderedSum definition_3_6
  simp_rw [exercise_3_2_16]
  have ht := (shiftedAtTop 1 (by norm_num)).const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have h := (ht.atTop_mul_atTop₀ (shiftedAtTop 2 (by norm_num))).const_div_atTop (a * r + b)
  simpa only [sub_zero] using (tendsto_const_nhds (x := (a * r + b) / 4)).sub h

abbrev FixedNumeratorTripleSeries := exercise_3_4_19

theorem exercise_3_4_19_index (a b : ℝ) :
    OrderedSum (fun k => (a * ((k : ℝ) + 1) + b) / ((k + 1 : ℝ) * (k + 2) * (k + 3)))
      ((a + b / 2) / 2) := by
  have h := ((shiftedAtTop 2 (by norm_num)).const_div_atTop a).add
    (((shiftedAtTop 1 (by norm_num)).atTop_mul_atTop₀
      (shiftedAtTop 2 (by norm_num))).const_div_atTop (b / 2))
  have ht : Tendsto (fun n : ℕ => (a * (n + 1 : ℝ) + b / 2) / ((n + 1 : ℝ) * (n + 2)))
      atTop (𝓝 0) := by
    rw [add_zero] at h
    apply h.congr
    intro n
    field_simp
    <;> ring
  unfold OrderedSum definition_3_6
  simp_rw [exercise_3_2_16_index]
  simpa only [sub_zero] using (tendsto_const_nhds (x := (a + b / 2) / 2)).sub ht

abbrev LinearNumeratorTripleSeries := exercise_3_4_19_index

theorem exercise_3_4_20 (x s : ℝ) :
    (1 + x ≠ 0 ∧ OrderedSum (fun k => x / (1 + x) ^ k) s) ↔
      (x = 0 ∧ s = 0) ∨ ((x < -2 ∨ 0 < x) ∧ s = 1 + x) := by
  by_cases hx : x = 0
  · subst x
    have hz : OrderedSum (fun k => (0 : ℝ) / (1 + 0) ^ k) 0 := by
      simp [OrderedSum, definition_3_6, tendsto_const_nhds]
    constructor
    · exact fun h => Or.inl ⟨rfl, theorem_3_7 h.2 hz⟩
    · rintro (⟨_, rfl⟩ | ⟨h, _⟩)
      · exact ⟨by norm_num, hz⟩
      · norm_num at h
  by_cases hd : 1 + x = 0
  · have : x = -1 := by linarith
    subst x
    norm_num
  let r := (1 + x)⁻¹
  have he : (fun k : ℕ => x / (1 + x) ^ k) = fun k => x * r ^ k := by
    simp only [r, inv_pow, div_eq_mul_inv]
  have hr : |r| < 1 ↔ x < -2 ∨ 0 < x := by
    rw [show |r| = |1 + x|⁻¹ from abs_inv _, inv_lt_one₀ (abs_pos.mpr hd), lt_abs]
    constructor <;> rintro (h | h)
    · right; linarith
    · left; linarith
    · right; linarith
    · left; linarith
  have hv (h : |r| < 1) : OrderedSum (fun k => x * r ^ k) (1 + x) := by
    have H : 1 + x = x * (1 / (1 - r)) := by
      rw [mul_one_div, eq_div_iff (sub_pos.mpr (lt_of_le_of_lt (le_abs_self _) h)).ne']
      unfold r
      field_simp
      <;> ring
    exact H.symm ▸ scaledGeometric x r h
  rw [he]
  constructor
  · rintro ⟨_, hs⟩
    have ht : OrderedSum (fun k => r ^ k) (x⁻¹ * s) := by
      simpa only [inv_mul_cancel_left₀ hx] using theorem_3_9 hs x⁻¹
    have h := ((p146_l47 _ _).mp ht).1
    exact Or.inr ⟨hr.mp h, theorem_3_7 hs (hv h)⟩
  · rintro (⟨hz, _⟩ | ⟨h, rfl⟩)
    · exact (hx hz).elim
    · exact ⟨hd, hv (hr.mpr h)⟩

abbrev AllParametersOfShiftedGeometricSeries := exercise_3_4_20

theorem exercise_3_4_21 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n => ∑ k ∈ range n, 1 / (a + ((k : ℝ) + 1) * b)) atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_)
    (p147_l17.2.2.atTop_div_const (show 0 < a + b by positivity))
  rw [Finset.sum_div]
  refine sum_le_sum fun k _ => ?_
  unfold HarmonicTerm p147_l14
  rw [div_div]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) ha.le]

abbrev PositiveArithmeticReciprocalsDiverge := @exercise_3_4_21

end Bruckner.ElementaryRealAnalysis.Chapter03
