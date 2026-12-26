import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Exercise 4.5.10, the optional proof without logarithms (PDF 95).
Separate the fixed-base factor a^y from (x/a)^y. In both factors
the estimates use only exponent laws and bounds by integer powers. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Filter Topology

private lemma betweenIntegerPowers {x y : ℝ} (positive : 0 < x) {m : ℕ}
    (bounded : |y| ≤ m) :
    min (x^m) (x^m)⁻¹ ≤ x^y ∧ x^y ≤ max (x^m) (x^m)⁻¹ := by
  obtain ⟨lower, upper⟩ := abs_le.mp bounded
  rw [← Real.rpow_natCast, ← Real.rpow_neg positive.le]
  rcases le_total 1 x with above | below
  · exact ⟨(min_le_right _ _).trans (Real.rpow_le_rpow_of_exponent_le above lower),
      (Real.rpow_le_rpow_of_exponent_le above upper).trans (le_max_left _ _)⟩
  · exact ⟨(min_le_left _ _).trans (Real.rpow_le_rpow_of_exponent_ge positive below upper),
      (Real.rpow_le_rpow_of_exponent_ge positive below lower).trans (le_max_right _ _)⟩

/-- For c > 1 choose n with c^n greater than both a and its reciprocal.
When |nt| ≤ 1 this forces a^t < c by comparison of nth powers. -/
private lemma smallExponentUpper {a c : ℝ} (positive : 0 < a) (above : 1 < c) :
    ∀ᶠ t : ℝ in 𝓝 0, a^t < c := by
  obtain ⟨n, large, nonzero⟩ := (((tendsto_pow_atTop_atTop_of_one_lt above).eventually
    (eventually_gt_atTop (max a a⁻¹))).and (eventually_gt_atTop 0)).exists
  have limit : Tendsto (fun t : ℝ => t * (n : ℝ)) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0)).mul_const (n : ℝ)
  filter_upwards [limit.eventually (Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) zero_lt_one)]
    with t small
  have bounded : |t * (n : ℝ)| ≤ ((1 : ℕ) : ℝ) := by
    rw [Nat.cast_one]
    exact abs_le.mpr small
  have bound := (betweenIntegerPowers positive bounded).2
  rw [pow_one, Real.rpow_mul_natCast positive.le] at bound
  exact (pow_lt_pow_iff_left₀ (Real.rpow_pos_of_pos positive t).le
    (zero_lt_one.trans above).le nonzero.ne').mp (bound.trans_lt large)

private lemma powerAsExponentVanishes {a : ℝ} (positive : 0 < a) :
    Tendsto (fun t : ℝ => a^t) (𝓝 0) (𝓝 1) := by
  refine tendsto_order.2 ⟨fun c below => ?_, fun c above => smallExponentUpper positive above⟩
  rcases le_or_gt c 0 with nonpositive | pos
  · exact Eventually.of_forall fun t => nonpositive.trans_lt (Real.rpow_pos_of_pos positive t)
  have negate : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ))
  filter_upwards [negate.eventually (smallExponentUpper positive ((one_lt_inv₀ pos).mpr below))]
    with t upper
  rw [Real.rpow_neg positive.le] at upper
  exact (inv_lt_inv₀ (Real.rpow_pos_of_pos positive t) pos).mp upper

theorem exercise_4_5_10_challenge :
    ContinuousOn (fun z : ℝ × ℝ => z.1 ^ z.2) (Ioi 0 ×ˢ univ) := by
  rintro ⟨a, b⟩ ⟨positive, _⟩
  change 0 < a at positive
  apply ContinuousAt.continuousWithinAt
  let F := 𝓝 (a, b)
  have base : Tendsto Prod.fst F (𝓝 a) := continuous_fst.tendsto (a, b)
  have exponent : Tendsto Prod.snd F (𝓝 b) := continuous_snd.tendsto (a, b)
  have ratio : Tendsto (fun z : ℝ × ℝ => z.1 / a) F (𝓝 1) := by
    simpa [div_self positive.ne'] using base.div_const a
  obtain ⟨m, larger⟩ := exists_nat_gt |b|
  have nearby := (base.eventually (lt_mem_nhds positive)).and
    (exponent.abs.eventually (gt_mem_nhds larger))
  have bounds := nearby.mono (fun z h => betweenIntegerPowers (div_pos h.1 positive) h.2.le)
  have power : Tendsto (fun z : ℝ × ℝ => (z.1 / a)^m) F (𝓝 1) := by
    simpa using ratio.pow m
  have inverse := power.inv₀ one_ne_zero
  have normalized : Tendsto (fun z : ℝ × ℝ => (z.1 / a)^z.2) F (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using power.min inverse)
      (by simpa using power.max inverse) (bounds.mono (fun _ h => h.1)) (bounds.mono (fun _ h => h.2))
  have difference : Tendsto (fun z : ℝ × ℝ => z.2 - b) F (𝓝 0) := by
    simpa using exponent.sub_const b
  have fixed := ((powerAsExponentVanishes positive).comp difference).mul_const (a^b)
  rw [one_mul] at fixed
  have product := normalized.mul fixed
  rw [one_mul] at product
  apply product.congr'
  filter_upwards [nearby] with z hz
  change (z.1 / a)^z.2 * (a^(z.2-b) * a^b) = z.1^z.2
  rw [← Real.rpow_add positive, sub_add_cancel, Real.div_rpow hz.1.le positive.le,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos positive _).ne']

abbrev RealPowerJointContinuityBySqueezing := exercise_4_5_10_challenge

end

end Tao.Analysis2.Chapter04
