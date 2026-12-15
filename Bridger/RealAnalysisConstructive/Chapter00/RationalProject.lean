import Bridger.RealAnalysisConstructive.Chapter00.Comparison
import Mathlib.Algebra.Order.Ring.Cast

/-! Exercises 2–4 and Proposition 0.2.9. Work on presentations, transporting laws
through cross-product equality. Inversion requires evidence about the numerator. -/

namespace Bridger.RealAnalysisConstructive.Chapter00

def Fraction.neg (r : Fraction) : Fraction := ⟨-r.num, r.den, r.nz⟩
def Fraction.negDen (r : Fraction) : Fraction := ⟨r.num, -r.den, neg_ne_zero.mpr r.nz⟩

def Fraction.mul (r s : Fraction) : Fraction :=
  ⟨r.num * s.num, r.den * s.den, mul_ne_zero r.nz s.nz⟩

def Fraction.recip (r : Fraction) (h : r.val ≠ 0) : Fraction :=
  ⟨r.den, r.num, fun e => h (by simp [Fraction.val, e])⟩

def Fraction.sub (r s : Fraction) : Fraction := r.add s.neg
def Fraction.quot (r s : Fraction) (h : s.val ≠ 0) : Fraction := r.mul (s.recip h)

theorem exercise_0_2_2_add (r s : Fraction) :
    (r.add s).val = r.val + s.val ∧ r.neg.val = -r.val ∧ r.neg.same r.negDen := by
  refine ⟨p021_l25 _ _, ?_, (definition_0_2_1_1 _ _).mp ?_⟩ <;>
    simp [Fraction.neg, Fraction.negDen, Fraction.val, neg_div, div_neg_eq_neg_div]

abbrev PairSumAndNegatives := exercise_0_2_2_add

theorem exercise_0_2_2_mul (r s : Fraction) :
    (r.mul s).val = r.val * s.val ∧ ∀ h : r.val ≠ 0, (r.recip h).val = 1 / r.val := by
  constructor
  · simp only [Fraction.val, Fraction.mul, Int.cast_mul, div_mul_div_comm]
  · intro h
    simp only [Fraction.val, Fraction.recip, one_div, inv_div]

abbrev PairProductAndReciprocal := exercise_0_2_2_mul

theorem exercise_0_2_2_sub (r s : Fraction) :
    (r.sub s).val = r.val - s.val ∧ ∀ h : s.val ≠ 0, (r.quot s h).val = r.val / s.val := by
  constructor
  · rw [Fraction.sub, p021_l25, (exercise_0_2_2_add s s).2.1, sub_eq_add_neg]
  · intro h
    rw [Fraction.quot, (exercise_0_2_2_mul _ _).1, (exercise_0_2_2_mul s s).2 h,
      one_div, div_eq_mul_inv]

abbrev PairDifferenceAndQuotient := exercise_0_2_2_sub

private theorem val_mul (r s : Fraction) : (r.mul s).val = r.val * s.val :=
  (exercise_0_2_2_mul r s).1

private theorem val_neg (r : Fraction) : r.neg.val = -r.val := (exercise_0_2_2_add r r).2.1

theorem exercise_0_2_2_a (r s t : Fraction) :
    (r.add s).same (s.add r) ∧ (r.mul s).same (s.mul r) ∧
    (r.mul (s.add t)).same ((r.mul s).add (r.mul t)) ∧
    ((r.add s).mul t).same ((r.mul t).add (s.mul t)) := by
  simp only [← definition_0_2_1_1, p021_l25, val_mul]
  exact ⟨add_comm _ _, mul_comm _ _, mul_add _ _ _, add_mul _ _ _⟩

abbrev RationalCommutativityAndDistribution := exercise_0_2_2_a

theorem exercise_0_2_2_b (r s t : Fraction) (h : r.same s) : (r.mul t).same (s.mul t) := by
  simp only [Fraction.same, Fraction.mul] at h ⊢
  calc
    _ = (r.num * s.den) * (t.num * t.den) := by ring
    _ = _ := by rw [h]; ring

abbrev FractionMultiplicationCongruence := exercise_0_2_2_b

theorem exercise_0_2_2_c (r : Fraction) :
    (r.add r.neg).val = 0 ∧ ∀ h : r.val ≠ 0, (r.mul (r.recip h)).val = 1 := by
  rw [p021_l25, (exercise_0_2_2_add r r).2.1]
  refine ⟨add_neg_cancel _, fun h => ?_⟩
  rw [(exercise_0_2_2_mul _ _).1, (exercise_0_2_2_mul r r).2 h, one_div, mul_inv_cancel₀ h]

abbrev RationalInverses := exercise_0_2_2_c

theorem exercise_0_2_2_d (r s : Fraction) :
    (r.neg.mul s).same (r.mul s.neg) ∧ (r.mul s.neg).same (r.mul s).neg := by
  simp [← definition_0_2_1_1, val_mul, val_neg, neg_mul, mul_neg]

abbrev RationalProductSigns := exercise_0_2_2_d

theorem exercise_0_2_2_e (r s t : Fraction) :
    ((r.add t).same (s.add t) → r.same s) ∧
    ((r.mul t).same (s.mul t) → t.val ≠ 0 → r.same s) := by
  simp only [← definition_0_2_1_1, p021_l25, val_mul]
  exact ⟨add_right_cancel, fun h ht => mul_right_cancel₀ ht h⟩

abbrev RationalCancellation := exercise_0_2_2_e

theorem exercise_0_2_2_f (r : Fraction) :
    r.neg.neg.same r ∧ ∀ h : r.val ≠ 0,
      ∃ h' : (r.recip h).val ≠ 0, ((r.recip h).recip h').same r := by
  constructor
  · rw [← definition_0_2_1_1, (exercise_0_2_2_add r.neg r).2.1,
      (exercise_0_2_2_add r r).2.1, neg_neg]
  · intro h
    have h' : (r.recip h).val ≠ 0 := by
      rw [(exercise_0_2_2_mul r r).2 h]
      exact div_ne_zero one_ne_zero h
    exact ⟨h', by unfold Fraction.same; rfl⟩

abbrev RationalDoubleInverses := exercise_0_2_2_f

theorem exercise_0_2_2_g_counterexample :
    (∃ r s t : ℚ, r > s ∧ t > 0 ∧ ¬ r * t > r * s) ∧
    (∃ r s t : ℚ, r < 0 ∧ ¬ r * t < r * s) := by
  exact ⟨⟨3, 2, 1, by norm_num⟩, ⟨-1, 2, 1, by norm_num⟩⟩

abbrev FaultyRationalComparisons := exercise_0_2_2_g_counterexample

theorem exercise_0_2_2_g_corrected (r s t : ℚ) :
    (r > s → t > 0 → r * t > s * t) ∧ (r > s → t < 0 → r * t < s * t) ∧
    (t > s → r > 0 → r * t > r * s) ∧ (t > s → r < 0 → r * t < r * s) :=
  ⟨fun h ht => mul_lt_mul_of_pos_right h ht, fun h ht => mul_lt_mul_of_neg_right h ht,
   fun h hr => mul_lt_mul_of_pos_left h hr, fun h hr => mul_lt_mul_of_neg_left h hr⟩

abbrev SignSensitiveScaling := exercise_0_2_2_g_corrected

theorem exercise_0_2_2_h_order (r s t : ℚ) :
    (r ≤ s ↔ ¬ s < r) ∧ r ≤ r ∧ (r ≤ s → s ≤ r → r = s) ∧
    (r ≤ s → s ≤ t → r ≤ t) ∧ (r ≤ s ∨ s ≤ r) ∧ (r + t ≤ s + t ↔ r ≤ s) ∧
    (0 < t → (r * t ≤ s * t ↔ r ≤ s)) ∧ (t < 0 → (r * t ≤ s * t ↔ s ≤ r)) := by
  refine ⟨(definition_0_2_4 _ _).1, le_rfl, le_antisymm, le_trans, le_total _ _,
    add_le_add_iff_right _, fun ht => mul_le_mul_iff_left₀ ht, fun ht => ?_⟩
  simpa only [mul_neg, neg_le_neg_iff] using
    (mul_le_mul_iff_left₀ (a := -t) (b := s) (c := r) (neg_pos.mpr ht))

abbrev RationalWeakOrderLaws := exercise_0_2_2_h_order

theorem exercise_0_2_2_h (r s : Fraction) :
    |r.val| = (↑|r.num| : ℚ) / (↑|r.den| : ℚ) ∧ |(r.mul s).val| = |r.val| * |s.val| := by
  constructor
  · simp only [Fraction.val, abs_div, Int.cast_abs]
  · rw [(exercise_0_2_2_mul _ _).1, abs_mul]

abbrev AbsoluteFractionProduct := exercise_0_2_2_h

theorem exercise_0_2_3_hint (m n : ℕ) : (m : ℤ) - n ≤ (m : ℤ) + n := by omega

abbrev DifferenceBound := exercise_0_2_3_hint

theorem exercise_0_2_3 (a b : ℤ) : |a + b| ≤ |a| + |b| := by
  apply abs_le.mpr
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb]; omega
  · rw [abs_of_nonneg ha, abs_of_nonpos hb]; omega
  · rw [abs_of_nonpos ha, abs_of_nonneg hb]; omega
  · rw [abs_of_nonpos ha, abs_of_nonpos hb]; omega

abbrev IntegerTriangle := exercise_0_2_3

theorem exercise_0_2_4 (r s : Fraction) : |r.val + s.val| ≤ |r.val| + |s.val| := by
  have hp : 0 < |(r.den : ℚ) * s.den| := abs_pos.mpr (mul_ne_zero r.den_ne s.den_ne)
  obtain ⟨hr, hs⟩ := r.scale s
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [add_mul |r.val|, ← abs_mul, ← abs_mul, ← abs_mul, add_mul, hr, hs]
  exact_mod_cast exercise_0_2_3 (r.num * s.den) (s.num * r.den)

abbrev TriangleByCommonDenominator := exercise_0_2_4

theorem proposition_0_2_9 (a b : ℚ) : |a + b| ≤ |a| + |b| := by
  simpa only [definition_0_2_1] using
    exercise_0_2_4 (Fraction.present a) (Fraction.present b)

abbrev RationalTriangle := proposition_0_2_9

end Bridger.RealAnalysisConstructive.Chapter00
