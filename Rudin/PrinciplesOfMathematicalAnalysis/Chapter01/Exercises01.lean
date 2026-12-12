import Rudin.PrinciplesOfMathematicalAnalysis.Chapter01.CutRationals
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter01.RealField
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter01

open scoped Pointwise

theorem exercise_1_1 (r : ℚ) (hr : r ≠ 0) (x : ℝ) (hx : Irrational x) :
    Irrational ((r : ℝ) + x) ∧ Irrational ((r : ℝ) * x) :=
  ⟨hx.ratCast_add r, hx.ratCast_mul hr⟩
abbrev RationalTranslationsAndScalingsOfIrrationals := @exercise_1_1

theorem exercise_1_2 : ¬ ∃ q : ℚ, q ^ 2 = 12 := by
  rintro ⟨q, hq⟩
  have hs : IsSquare (12 : ℚ) := ⟨q, by nlinarith [hq]⟩
  have hn : IsSquare (12 : ℕ) := Rat.isSquare_natCast_iff.mp hs
  obtain ⟨n, hn⟩ := hn
  have hlt : n < 4 := by nlinarith
  interval_cases n <;> norm_num at hn
abbrev NoRationalSquareIsTwelve := @exercise_1_2

theorem exercise_1_3 {F : Type*} [Field F] :
    (∀ x y z : F, x ≠ 0 → x * y = x * z → y = z) ∧
    (∀ x y : F, x ≠ 0 → x * y = x → y = 1) ∧
    (∀ x y : F, x ≠ 0 → x * y = 1 → y = 1 / x) ∧
    (∀ x : F, x ≠ 0 → 1 / (1 / x) = x) :=
  ⟨fun _ _ _ hx h => proposition_1_15a hx h,
   fun _ _ hx h => proposition_1_15b hx h,
   fun _ _ hx h => proposition_1_15c hx h,
   fun _ hx => proposition_1_15d hx⟩
abbrev MultiplicativeCancellationExercises := @exercise_1_3

theorem exercise_1_4 {α : Type*} [Preorder α] {E : Set α} (hne : E.Nonempty)
    {a b : α} (ha : a ∈ lowerBounds E) (hb : b ∈ upperBounds E) : a ≤ b := by
  obtain ⟨x, hx⟩ := hne
  exact (ha hx).trans (hb hx)
abbrev LowerBoundBelowUpperBound := @exercise_1_4

theorem exercise_1_5 (A : Set ℝ) (_hne : A.Nonempty) (_hb : BddBelow A) :
    sInf A = -sSup (-A) := by rw [Real.sSup_neg, neg_neg]
abbrev InfimumAsNegativeSupremum := @exercise_1_5

theorem exercise_1_6a (b : ℝ) (hb : 1 < b) (m n p q : ℤ)
    (_hn : 0 < n) (_hq : 0 < q) (h : (m : ℚ) / n = (p : ℚ) / q) :
    (b ^ m) ^ (1 / (n : ℝ)) = (b ^ p) ^ (1 / (q : ℝ)) := by
  have hb0 : 0 ≤ b := (lt_trans zero_lt_one hb).le
  rw [← Real.rpow_intCast, ← Real.rpow_mul hb0, ← Real.rpow_intCast, ← Real.rpow_mul hb0]
  congr 1
  have h' : (m : ℝ) / n = (p : ℝ) / q := by exact_mod_cast h
  simpa only [div_eq_mul_inv, one_mul] using h'
abbrev RationalPowerIndependentOfFraction := @exercise_1_6a

noncomputable def exercise_1_6_rational_power (b : ℝ) (r : ℚ) : ℝ := b ^ (r : ℝ)
noncomputable abbrev RationalExponentPower := @exercise_1_6_rational_power

theorem exercise_1_6b (b : ℝ) (hb : 1 < b) (r s : ℚ) :
    exercise_1_6_rational_power b (r + s) =
      exercise_1_6_rational_power b r * exercise_1_6_rational_power b s := by
  simp only [exercise_1_6_rational_power, Rat.cast_add,
    Real.rpow_add (lt_trans zero_lt_one hb)]
abbrev RationalExponentsAddMultiplicatively := @exercise_1_6b

def exercise_1_6_lower_powers (b x : ℝ) : Set ℝ :=
  {z | ∃ t : ℚ, (t : ℝ) ≤ x ∧ z = b ^ (t : ℝ)}
abbrev RationalPowersBelowExponent := @exercise_1_6_lower_powers

theorem helper_lower_powers_lub (b x : ℝ) (hb : 1 < b) :
    IsLUB (exercise_1_6_lower_powers b x) (b ^ x) := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  refine ⟨?_, ?_⟩
  · rintro z ⟨t, ht, rfl⟩
    exact Real.rpow_le_rpow_of_exponent_le hb.le ht
  · intro y hy
    by_contra hn
    have hylt : y < b ^ x := lt_of_not_ge hn
    by_cases hy0 : 0 < y
    · have hlog : Real.logb b y < x := (Real.logb_lt_iff_lt_rpow hb hy0).mpr hylt
      obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn hlog
      have hyt : y < b ^ (t : ℝ) := (Real.logb_lt_iff_lt_rpow hb hy0).mp ht1
      exact (not_le_of_gt hyt) (hy ⟨t, ht2.le, rfl⟩)
    · obtain ⟨t, ht⟩ := exists_rat_lt x
      have hyt : y < b ^ (t : ℝ) := lt_of_le_of_lt (le_of_not_gt hy0) (Real.rpow_pos_of_pos hb0 _)
      exact (not_le_of_gt hyt) (hy ⟨t, ht.le, rfl⟩)
abbrev RationalLowerPowersHavePowerAsSupremum := @helper_lower_powers_lub

theorem exercise_1_6c (b : ℝ) (hb : 1 < b) (r : ℚ) :
    exercise_1_6_rational_power b r = sSup (exercise_1_6_lower_powers b r) := by
  exact ((helper_lower_powers_lub b r hb).csSup_eq ⟨b ^ (r : ℝ), r, le_rfl, rfl⟩).symm
abbrev RationalPowerAsSupremum := @exercise_1_6c

noncomputable def exercise_1_6_real_power (b x : ℝ) : ℝ := sSup (exercise_1_6_lower_powers b x)
noncomputable abbrev RealPowerByRationalSupremum := @exercise_1_6_real_power

theorem helper_real_power_eq_rpow (b x : ℝ) (hb : 1 < b) :
    exercise_1_6_real_power b x = b ^ x := by
  obtain ⟨t, ht⟩ := exists_rat_lt x
  exact (helper_lower_powers_lub b x hb).csSup_eq ⟨b ^ (t : ℝ), t, ht.le, rfl⟩
abbrev SupremumPowerAgreesWithRealPower := @helper_real_power_eq_rpow

theorem exercise_1_6d (b : ℝ) (hb : 1 < b) (x y : ℝ) :
    exercise_1_6_real_power b (x + y) = exercise_1_6_real_power b x * exercise_1_6_real_power b y := by
  simp only [helper_real_power_eq_rpow _ _ hb, Real.rpow_add (lt_trans zero_lt_one hb)]
abbrev RealExponentsAddMultiplicatively := @exercise_1_6d

theorem exercise_1_7a (b : ℝ) (hb : 1 < b) (n : ℕ) :
    (n : ℝ) * (b - 1) ≤ b ^ n - 1 := by
  have h := one_add_mul_sub_le_pow (show -1 ≤ b by linarith) n
  linarith
abbrev BernoulliBoundForLogarithmConstruction := @exercise_1_7a

theorem exercise_1_7b (b : ℝ) (hb : 1 < b) {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * (b ^ (1 / (n : ℝ)) - 1) ≤ b - 1 := by
  have hp := Real.rpow_pos_of_pos (lt_trans zero_lt_one hb) (1 / (n : ℝ))
  have h := one_add_mul_sub_le_pow (show -1 ≤ b ^ (1 / (n : ℝ)) by linarith) n
  rw [one_div, Real.rpow_inv_natCast_pow (by linarith) (Nat.ne_of_gt hn)] at h
  rw [one_div]
  linarith
abbrev RootDeviationBound := @exercise_1_7b

theorem exercise_1_7c (b t : ℝ) (hb : 1 < b) (ht : 1 < t) {n : ℕ} (hn : 0 < n)
    (hsize : (b - 1) / (t - 1) < n) : b ^ (1 / (n : ℝ)) < t := by
  have h := exercise_1_7b b hb hn
  have h' := (div_lt_iff₀ (show 0 < t - 1 by linarith)).mp hsize
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  nlinarith
abbrev RootsApproachOneBound := @exercise_1_7c

theorem helper_eventually_small_reciprocal (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < n ∧ 1 / (n : ℝ) < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / ε) 0)
  refine ⟨N, ?_⟩
  intro n hn
  have hN0 : 0 < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
  have hNε : 1 / ε < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
  have hnn : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := hN0.trans_le hnn
  refine ⟨by exact_mod_cast hn0, (div_lt_iff₀ hn0).mpr ?_⟩
  have h := (div_lt_iff₀ hε).mp hNε
  nlinarith
abbrev EventuallySmallPositiveReciprocals := @helper_eventually_small_reciprocal

theorem exercise_1_7d (b y w : ℝ) (hb : 1 < b) (hy : 0 < y) (hw : b ^ w < y) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < n ∧ b ^ (w + 1 / (n : ℝ)) < y := by
  have hlog : w < Real.logb b y := (Real.lt_logb_iff_rpow_lt hb hy).mpr hw
  obtain ⟨N, hN⟩ := helper_eventually_small_reciprocal (Real.logb b y - w) (by linarith)
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨hn0, hsmall⟩ := hN n hn
  exact ⟨hn0, (Real.lt_logb_iff_rpow_lt hb hy).mp (by linarith)⟩
abbrev ExponentsCanIncreaseBelowTarget := @exercise_1_7d

theorem exercise_1_7e (b y w : ℝ) (hb : 1 < b) (hy : 0 < y) (hw : y < b ^ w) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < n ∧ y < b ^ (w - 1 / (n : ℝ)) := by
  have hlog : Real.logb b y < w := (Real.logb_lt_iff_lt_rpow hb hy).mpr hw
  obtain ⟨N, hN⟩ := helper_eventually_small_reciprocal (w - Real.logb b y) (by linarith)
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨hn0, hsmall⟩ := hN n hn
  exact ⟨hn0, (Real.logb_lt_iff_lt_rpow hb hy).mp (by linarith)⟩
abbrev ExponentsCanDecreaseAboveTarget := @exercise_1_7e

def exercise_1_7_lower_exponents (b y : ℝ) : Set ℝ := {w | b ^ w < y}
abbrev ExponentsWithPowerBelowTarget := @exercise_1_7_lower_exponents

theorem exercise_1_7f (b y : ℝ) (hb : 1 < b) (hy : 0 < y) :
    IsLUB (exercise_1_7_lower_exponents b y) (Real.logb b y) ∧
    b ^ sSup (exercise_1_7_lower_exponents b y) = y := by
  have heq : exercise_1_7_lower_exponents b y = Set.Iio (Real.logb b y) := by
    ext w
    exact (Real.lt_logb_iff_rpow_lt hb hy).symm
  rw [heq]
  exact ⟨isLUB_Iio, by rw [csSup_Iio]; exact Real.rpow_logb (by linarith) (ne_of_gt hb) hy⟩
abbrev SupremumConstructsLogarithm := @exercise_1_7f

theorem exercise_1_7g (b y : ℝ) (hb : 1 < b) (hy : 0 < y) :
    ∃! x : ℝ, b ^ x = y := by
  refine ⟨Real.logb b y, Real.rpow_logb (by linarith) (ne_of_gt hb) hy, ?_⟩
  intro x hx
  exact (Real.strictMono_rpow_of_base_gt_one hb).injective
    (hx.trans (Real.rpow_logb (by linarith) (ne_of_gt hb) hy).symm)
abbrev LogarithmExistsUniquely := @exercise_1_7g

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter01
