import Bruckner.ElementaryRealAnalysis.Chapter09.PointwiseExercisesLimits
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Exercises 9.3.1–2. Classifications on arbitrary sets. Sequence position
`n` is the book's `n + 1`. The common domain in 9.3.1 omits the pole −1. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Set Filter
open scoped Topology

private theorem foldedPowerError (x : ℝ) (hx : x ≠ -1) (n : ℕ) :
    let y := if |x| < 1 then x else if x = 1 then 0 else x⁻¹
    |y| < 1 ∧
    |x ^ (n + 1) / (1 + x ^ (n + 1)) - (if |x| < 1 then 0 else if x = 1 then 1 / 2 else 1)| =
      |y ^ (n + 1) / (1 + y ^ (n + 1))| := by
  intro y
  by_cases hi : |x| < 1
  · simp [y, hi]
  by_cases he : x = 1
  · subst x
    norm_num [y]
  have ho : 1 < |x| := by
    rcases le_total 0 x with hp | hn
    · rw [abs_of_nonneg hp] at hi ⊢
      exact lt_of_le_of_ne (le_of_not_gt hi) (Ne.symm he)
    · rw [abs_of_nonpos hn] at hi ⊢
      exact lt_of_le_of_ne (le_of_not_gt hi) (by intro h; apply hx; linarith)
  have hne := pow_ne_zero (n + 1) (show x ≠ 0 by rintro rfl; norm_num at ho)
  have hd : 1 + x ^ (n + 1) ≠ 0 :=
    fun h => hx ((exercise_9_2_1.1 x (n + 1)).mp h).1
  have hr : (x⁻¹) ^ (n + 1) / (1 + (x⁻¹) ^ (n + 1)) = 1 / (1 + x ^ (n + 1)) := by
    simpa only [add_div, div_self hne, one_div, inv_pow, add_comm] using
      div_div_div_cancel_right₀ hne (1 : ℝ) (1 + x ^ (n + 1))
  simp only [y, if_neg hi, if_neg he, abs_inv, hr, div_sub_one hd]
  refine ⟨inv_lt_one_of_one_lt₀ ho, ?_⟩
  rw [show x ^ (n + 1) - (1 + x ^ (n + 1)) = -1 by ring, neg_div, abs_neg]

/- The folded radius is |x| inside the unit circle and 1/|x| outside.
The isolated value at +1 contributes no error, hence radius zero. -/
theorem exercise_9_3_1 (D : Set ℝ) (hD : ∀ x ∈ D, x ≠ -1) :
    UniformLimitOn (fun n x => x ^ (n + 1) / (1 + x ^ (n + 1)))
      (fun x => if |x| < 1 then 0 else if x = 1 then 1 / 2 else 1) D ↔
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ∀ x ∈ D, |if |x| < 1 then x else if x = 1 then 0 else x⁻¹| ≤ r := by
  let y := fun x : ℝ => if |x| < 1 then x else if x = 1 then 0 else x⁻¹
  rw [definition_9_9_iff]
  constructor
  · intro h
    obtain ⟨N, hN⟩ := h (1 / 4) (by norm_num)
    let t := (N : ℝ) + 1
    have h₁ : 1 ≤ t := by simp [t]
    have ht : 0 < t := zero_lt_one.trans_le h₁
    refine ⟨1 - (1 / 2) / t, sub_nonneg.mpr ((div_le_iff₀ ht).mpr (by linarith)),
      sub_lt_self _ (by positivity), fun x hx => ?_⟩
    have hy : |y x| < 1 := (foldedPowerError x (hD x hx) N).1
    have hp : |y x ^ (N + 1)| < 1 := by
      rw [abs_pow]
      exact pow_lt_one₀ (abs_nonneg _) hy (Nat.succ_ne_zero _)
    have hd : 0 < 1 + y x ^ (N + 1) := by linarith [(abs_lt.mp hp).1]
    have hq := hN N le_rfl x hx
    rw [(foldedPowerError x (hD x hx) N).2] at hq
    change |y x ^ (N + 1) / (1 + y x ^ (N + 1))| < 1 / 4 at hq
    rw [abs_div, abs_of_pos hd, div_lt_iff₀ hd] at hq
    have hs : |y x| ^ (N + 1) < 1 / 2 := by
      rw [← abs_pow]
      linarith [(abs_lt.mp hp).2]
    have hl := (one_add_mul_sub_le_pow ((by norm_num : (-1 : ℝ) ≤ 0).trans (abs_nonneg (y x)))
      (N + 1)).trans_lt hs
    rw [Nat.cast_add, Nat.cast_one] at hl
    change 1 + t * (|y x| - 1) < 1 / 2 at hl
    change |y x| ≤ 1 - (1 / 2) / t
    rw [le_sub_comm, div_le_iff₀ ht]
    linarith
  · rintro ⟨r, hr₀, hr, hb⟩ ε hε
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (ht.eventually (gt_mem_nhds (lt_min (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hε))))
    refine ⟨N, fun n hn x hx => ?_⟩
    rw [(foldedPowerError x (hD x hx) n).2]
    change |y x ^ (n + 1) / (1 + y x ^ (n + 1))| < ε
    have hs : |y x ^ (n + 1)| < min (1 / 2) (ε / 2) := by
      rw [abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) (hb x hx) _).trans_lt
        (hN (n + 1) (hn.trans (Nat.le_succ n)))
    obtain ⟨hs₁, hs₂⟩ := lt_min_iff.mp hs
    have hd : 1 / 2 < 1 + y x ^ (n + 1) := by linarith [(abs_lt.mp hs₁).1]
    have hd₀ : 0 < 1 + y x ^ (n + 1) := by linarith
    rw [abs_div, abs_of_pos hd₀, div_lt_iff₀ hd₀]
    linarith [mul_lt_mul_of_pos_left hd hε]

abbrev PowerQuotientUniformExactlyWithFoldedRadiusGap := exercise_9_3_1

private theorem positiveIndexAtTop :
    Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
    (tendsto_natCast_atTop_atTop (R := ℝ))

theorem exercise_9_3_2_negative {x : ℝ} (hx : x < 0) :
    Tendsto (fun n : ℕ => x ^ 2 * Real.exp (-(((n : ℝ) + 1) * x))) atTop atTop ∧
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 2 *
      (x ^ 2 * Real.exp (-(((n : ℝ) + 1) * x)))) atTop atTop := by
  have ht : Tendsto (fun n : ℕ => x ^ 2 * Real.exp (-(((n : ℝ) + 1) * x))) atTop atTop := by
    simpa only [Function.comp_def, mul_neg] using
      (Real.tendsto_exp_atTop.comp (positiveIndexAtTop.atTop_mul_const (neg_pos.mpr hx))).const_mul_atTop
        (sq_pos_of_ne_zero hx.ne)
  refine ⟨ht, tendsto_atTop_mono (fun n => ?_) ht⟩
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (show 1 ≤ (n : ℝ) + 1 by simp))

abbrev BothQuadraticExponentialsDivergeAtNegativePoints := @exercise_9_3_2_negative

theorem exercise_9_3_2_a (D : Set ℝ) :
    UniformLimitOn (fun n x => x ^ 2 * Real.exp (-(((n : ℝ) + 1) * x))) (fun _ => 0) D ↔
      D ⊆ Ici 0 := by
  constructor
  · intro hu x hx
    exact le_of_not_gt fun hn => not_tendsto_nhds_of_tendsto_atTop (exercise_9_3_2_negative hn).1 0
      (hu.tendsto_at hx)
  intro h
  have ht : Tendsto (fun n : ℕ => (2 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2).pow 2)
  refine (definition_9_9_iff ..).mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hε))
  refine ⟨N, fun n hn x hx => ?_⟩
  let t := (n : ℝ) + 1
  have ht₀ : 0 < t := by unfold t; positivity
  have hx₀ : 0 ≤ x := h hx
  have hsq : (t * x / 2) ^ 2 ≤ Real.exp (t * x) := by
    calc
      _ ≤ Real.exp (t * x / 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (t * x / 2)]) 2
      _ = _ := by rw [sq, ← Real.exp_add, add_halves]
  change |x ^ 2 * Real.exp (-(t * x)) - 0| < ε
  rw [sub_zero, abs_of_nonneg (by positivity)]
  refine lt_of_le_of_lt ?_ (hN n hn)
  change x ^ 2 * Real.exp (-(t * x)) ≤ (2 / t) ^ 2
  rw [Real.exp_neg, ← div_eq_mul_inv, div_pow,
    div_le_div_iff₀ (Real.exp_pos _) (by positivity : 0 < t ^ 2)]
  linarith

abbrev QuadraticExponentialUniformOnNonnegativeSets := exercise_9_3_2_a

theorem exercise_9_3_2_b (D : Set ℝ) :
    UniformLimitOn
      (fun n x => ((n : ℝ) + 1) ^ 2 * (x ^ 2 * Real.exp (-(((n : ℝ) + 1) * x))))
      (fun _ => 0) D ↔
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ D, x = 0 ∨ δ ≤ x := by
  constructor
  · intro hu
    obtain ⟨N, hN⟩ := (definition_9_9_iff ..).mp hu _ (Real.exp_pos (-3))
    have hN₀ : 0 < (N : ℝ) + 1 := by positivity
    refine ⟨1 / ((N : ℝ) + 1), one_div_pos.mpr hN₀, fun x hx => ?_⟩
    have hx₀ : 0 ≤ x := by
      by_contra! hn
      exact not_tendsto_nhds_of_tendsto_atTop (exercise_9_3_2_negative hn).2 0 (hu.tendsto_at hx)
    rcases hx₀.eq_or_lt with h | h
    · exact Or.inl h.symm
    right
    by_contra! hsmall
    let n := ⌈1 / x⌉₊
    have hn : 1 / x ≤ (n : ℝ) := Nat.le_ceil _
    have hupper : (n : ℝ) < 1 / x + 1 := Nat.ceil_lt_add_one (by positivity)
    have hnN : N ≤ n := by
      apply (Nat.cast_le (α := ℝ)).mp
      have hh : (N : ℝ) + 1 < 1 / x :=
        (lt_div_iff₀ h).mpr (by linarith [(lt_div_iff₀ hN₀).mp hsmall])
      linarith
    have hx₁ : x ≤ 1 := hsmall.le.trans (div_le_self zero_le_one (by simp))
    let z := ((n : ℝ) + 1) * x
    have hz : 1 ≤ z := by unfold z; linarith [(div_le_iff₀ h).mp hn]
    have hz' : z ≤ 3 := by
      have he := mul_lt_mul_of_pos_right hupper h
      rw [add_mul, div_mul_cancel₀ _ h.ne'] at he
      unfold z
      linarith
    have hbound : Real.exp (-3) ≤ z ^ 2 * Real.exp (-z) :=
      (Real.exp_le_exp.mpr (neg_le_neg hz')).trans
        (le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ hz))
    have hbad := hN n hnN x hx
    rw [sub_zero, ← mul_assoc, ← mul_pow] at hbad
    exact hbad.not_ge (hbound.trans (le_abs_self _))
  · rintro ⟨δ, hδ, hD⟩
    refine (definition_9_9_iff ..).mpr fun ε hε => ?_
    obtain ⟨R, hR⟩ := eventually_atTop.mp
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).eventually (gt_mem_nhds hε))
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((positiveIndexAtTop.atTop_mul_const hδ).eventually (eventually_ge_atTop R))
    refine ⟨N, fun n hn x hx => ?_⟩
    rcases hD x hx with rfl | h
    · simpa using hε
    rw [sub_zero, ← mul_assoc, ← mul_pow, abs_of_nonneg (by positivity)]
    exact hR _ ((hN n hn).trans (mul_le_mul_of_nonneg_left h (by positivity)))

abbrev RescaledQuadraticExponentialNeedsGapAtZero := exercise_9_3_2_b

end Bruckner.ElementaryRealAnalysis.Chapter09
