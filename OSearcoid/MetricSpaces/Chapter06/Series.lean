import OSearcoid.MetricSpaces.Chapter06.RootBounds
import OSearcoid.MetricSpaces.Chapter06.Interleaving
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter06

open Filter Chapter02
open scoped Topology

def exercise_6_5_definition (n : ℕ) : ℝ :=
  (if n % 2 = 0 then 1 else 2) / ((n : ℝ)+1)^2
abbrev AlternatingInverseSquares := exercise_6_5_definition

private theorem fixedNumerator (c : ℝ) (positive : 0 < c) :
    Tendsto (roots (fun n => c / ((n : ℝ)+1)^2)) atTop (𝓝 1) := by
  have grow : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have divisor : Tendsto (fun n : ℕ => ((n : ℝ)+1)^reciprocal n) atTop (𝓝 1) :=
    tendsto_rpow_div.comp grow
  have estimate := (constantRoot positive).div (divisor.pow 2) (by norm_num)
  have power (n : ℕ) : (((n : ℝ)+1)^2) ^ reciprocal n =
      (((n : ℝ)+1)^reciprocal n)^2 := by
    rw [← Real.rpow_natCast_mul (by positivity), mul_comm,
      Real.rpow_mul_natCast (by positivity)]
  rw [one_pow, div_one] at estimate
  apply estimate.congr'
  refine Eventually.of_forall fun n => ?_
  change c ^ reciprocal n / (((n : ℝ)+1)^reciprocal n)^2 =
    (c / ((n : ℝ)+1)^2) ^ reciprocal n
  rw [Real.div_rpow positive.le (sq_nonneg _), power]

theorem p118_l28 : Tendsto (roots AlternatingInverseSquares) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (fixedNumerator 1 zero_lt_one)
    (fixedNumerator 2 (by norm_num))
  · intro n
    unfold roots AlternatingInverseSquares exercise_6_5_definition
    apply Real.rpow_le_rpow (by positivity) _ (by unfold reciprocal; positivity)
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    split <;> norm_num
  intro n
  unfold roots AlternatingInverseSquares exercise_6_5_definition
  split <;> apply Real.rpow_le_rpow (by positivity) _ (by unfold reciprocal; positivity) <;>
    apply div_le_div_of_nonneg_right _ (sq_nonneg _) <;> norm_num
abbrev AlternatingInverseSquareRootsTendToOne := p118_l28

theorem p118_l29 :
    Tendsto (ratios AlternatingInverseSquares ∘ fun n => 2*n) atTop (𝓝 2) ∧
    Tendsto (ratios AlternatingInverseSquares ∘ fun n => 2*n+1) atTop (𝓝 (1/2)) := by
  have factor : Tendsto (fun n : ℕ => (((n : ℝ)+1)/(n+1+1 : ℝ))^2) atTop (𝓝 1) := by
    simpa using (((tendsto_add_atTop_iff_nat 1).mpr (tendsto_natCast_div_add_atTop (1 : ℝ))).pow 2)
  constructor
  · have limit := (factor.comp oddIndices.tendsto_atTop).const_mul 2
    rw [mul_one] at limit
    apply limit.congr'
    refine Eventually.of_forall fun n => ?_
    simp only [Function.comp_apply, ratios, AlternatingInverseSquares, exercise_6_5_definition,
      show 2*n%2 = 0 by omega, show ¬ (2*n+1)%2 = 0 by omega, if_true, if_false]
    push_cast
    field_simp
    <;> ring
  have limit := (factor.comp evenIndices.tendsto_atTop).const_mul (1/2)
  rw [mul_one] at limit
  apply limit.congr'
  refine Eventually.of_forall fun n => ?_
  simp only [Function.comp_apply, ratios, AlternatingInverseSquares, exercise_6_5_definition,
    show (2*n+1+1)%2 = 0 by omega, show ¬ (2*n+1)%2 = 0 by omega, if_true, if_false]
  push_cast
  field_simp
  <;> ring
abbrev AlternatingInverseSquareRatiosApproachTwoAndHalf := p118_l29

theorem exercise_6_5 :
    LowerLimit (ratios AlternatingInverseSquares) < UpperLimit (roots AlternatingInverseSquares) ∧
    UpperLimit (roots AlternatingInverseSquares) < UpperLimit (ratios AlternatingInverseSquares) := by
  rw [(p110_l26.mp p118_l28).2]
  exact ⟨(exercise_6_12 evenIndices p118_l29.2).1.trans_lt
    (EReal.coe_lt_coe_iff.mpr (by norm_num)),
    (EReal.coe_lt_coe_iff.mpr (by norm_num : (1 : ℝ) < 2)).trans_le
      (exercise_6_12 oddIndices p118_l29.1).2⟩
abbrev BothRatioBoundsCanBeStrict := exercise_6_5

variable {a : ℕ → ℝ}

theorem positiveSeriesByPartialSums (positive : ∀ n, 0 < a n) :
    Summable a ↔ ∃ total : ℝ,
      Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, a i) atTop (𝓝 total) :=
  exists_congr fun total => hasSum_iff_tendsto_nat_of_nonneg (fun i => (positive i).le) total

private theorem geometricScale (positive : ∀ n, 0 < a n) (small : UpperLimit a < 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ UpperLimit a < r := by
  obtain ⟨r, above, below⟩ := EReal.exists_between_coe_real small
  have positiveScale := ((lowerNonnegative positive).trans (exercise_6_3_iii _)).trans_lt above
  exact ⟨r, by exact_mod_cast positiveScale, by exact_mod_cast below, above⟩

theorem p300_l41 (positive : ∀ n, 0 < a n) (small : UpperLimit (roots a) < 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ k, ∀ n ≥ k, a n < r^(n+1) := by
  obtain ⟨r, pos, less, bound⟩ := geometricScale (rootsPositive positive) small
  obtain ⟨k, near⟩ := eventually_atTop.mp (eventuallyBelow bound)
  refine ⟨r, pos, less, k, fun n later => ?_⟩
  have root := near n later
  have power := pow_lt_pow_left₀ root (rootsPositive positive n).le (Nat.succ_ne_zero n)
  simpa only [roots, reciprocal, one_div, ← Nat.cast_succ,
    Real.rpow_inv_natCast_pow (positive n).le (Nat.succ_ne_zero n)] using power
abbrev RootCeilingBelowOneProvidesGeometricMajorant := @p300_l41

theorem p300_l44 {r : ℝ} (pos : 0 < r) (less : r < 1) (k : ℕ) :
    Summable (fun n : ℕ => r^(n+1+k)) :=
  (summable_nat_add_iff k).mpr ((summable_nat_add_iff 1).mpr
    (summable_geometric_of_lt_one pos.le less)) |>.congr fun n => by
      rw [show n+1+k = n+k+1 by omega]
abbrev ShiftedGeometricMajorantIsSummable := @p300_l44

theorem exercise_6_7_convergent (positive : ∀ n, 0 < a n) (small : UpperLimit (roots a) < 1) :
    Summable a := by
  obtain ⟨r, pos, less, k, near⟩ := p300_l41 positive small
  refine (summable_nat_add_iff k).mp (Summable.of_norm_bounded_eventually_nat
    (p300_l44 pos less k) (Eventually.of_forall fun n => ?_))
  rw [Real.norm_eq_abs, abs_of_pos (positive _), show n+1+k = n+k+1 by omega]
  exact (near (n+k) (by omega)).le
abbrev RootTestConvergenceForPositiveSeries := @exercise_6_7_convergent

theorem p300_l48 (positive : ∀ n, 0 < a n) (large : 1 < UpperLimit (roots a)) :
    ¬ Tendsto a atTop (𝓝 0) := by
  intro tends
  apply large.not_ge
  apply limsup_le_of_le (h := ?_)
  filter_upwards [tends.eventually (gt_mem_nhds zero_lt_one)] with n small
  have bound := Real.rpow_le_rpow (positive n).le small.le
    (show 0 ≤ reciprocal n by unfold reciprocal; positivity)
  rw [Real.one_rpow] at bound
  simpa [extended, roots] using EReal.coe_le_coe_iff.mpr bound
abbrev RootUpperLimitAboveOnePreventsNullTerms := @p300_l48

theorem exercise_6_7_divergent (positive : ∀ n, 0 < a n) (large : 1 < UpperLimit (roots a)) :
    ¬ Summable a := fun series => p300_l48 positive large series.tendsto_atTop_zero
abbrev RootTestDivergenceForPositiveSeries := @exercise_6_7_divergent

theorem p300_l51 (positive : ∀ n, 0 < a n) (small : UpperLimit (ratios a) < 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ k, (∀ n ≥ k, a (n+1) < r*a n) ∧
      (∀ n, a (n+k) ≤ a k*r^n) ∧ Summable (fun n : ℕ => a k*r^n) ∧
      Summable (fun n => a (n+k)) := by
  obtain ⟨r, pos, less, bound⟩ := geometricScale (ratiosPositive positive) small
  obtain ⟨k, step, majorant⟩ := p300_l19 positive pos bound
  have estimate (n : ℕ) : a (n+k) ≤ a k*r^n := by
    rcases Nat.eq_zero_or_pos n with rfl | nonzero
    · simp
    rw [add_comm n k, mul_comm]
    exact (majorant n nonzero).le
  have summable := (summable_geometric_of_lt_one pos.le less).mul_left (a k)
  exact ⟨r, pos, less, k, step, estimate, summable,
    Summable.of_norm_bounded_eventually_nat summable (Eventually.of_forall fun n => by
      rw [Real.norm_eq_abs, abs_of_pos (positive _)]; exact estimate n)⟩
abbrev RatioCeilingGivesSummableShiftedGeometricComparison := @p300_l51

theorem exercise_6_8_convergent (positive : ∀ n, 0 < a n) (small : UpperLimit (ratios a) < 1) :
    Summable a := by
  obtain ⟨_, _, _, k, _, _, _, tail⟩ := p300_l51 positive small
  exact (summable_nat_add_iff k).mp tail
abbrev RatioTestConvergenceForPositiveSeries := @exercise_6_8_convergent

theorem p300_l58 (positive : ∀ n, 0 < a n) (large : 1 < LowerLimit (ratios a)) :
    ¬ Tendsto a atTop (𝓝 0) :=
  p300_l48 positive ((large.trans_le (exercise_6_4_lower positive)).trans_le (exercise_6_3_iii _))
abbrev RatioLowerLimitAboveOnePreventsNullTerms := @p300_l58

theorem exercise_6_8_divergent (positive : ∀ n, 0 < a n) (large : 1 < LowerLimit (ratios a)) :
    ¬ Summable a := fun series => p300_l58 positive large series.tendsto_atTop_zero
abbrev RatioTestDivergenceForPositiveSeries := @exercise_6_8_divergent

theorem exercise_6_9_limit (z w : ℂ) : Tendsto (fun n : ℕ => z^(n+1)) atTop (𝓝 w) ↔
    (‖z‖ < 1 ∧ w = 0) ∨ (z = 1 ∧ w = 1) := by
  rw [tendsto_add_atTop_iff_nat (f := fun n : ℕ => z^n) 1]
  constructor
  · intro limit
    by_cases one : z = 1
    · subst z
      exact Or.inr ⟨rfl, tendsto_nhds_unique limit (by simpa using
        (tendsto_const_nhds (x := (1 : ℂ)) (f := (atTop : Filter ℕ))))⟩
    have shifted := (tendsto_add_atTop_iff_nat 1).mpr limit
    have fixed : w = w*z := tendsto_nhds_unique shifted (by simpa [pow_succ] using limit.mul_const z)
    have zero : w = 0 := by
      have product : w*(1-z) = 0 := by rw [mul_sub, mul_one, ← fixed, sub_self]
      exact (mul_eq_zero.mp product).resolve_right (sub_ne_zero.mpr (Ne.symm one))
    subst w
    exact Or.inl ⟨tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp limit, rfl⟩
  rintro (⟨small, rfl⟩ | ⟨rfl, rfl⟩)
  · exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one small
  simp only [one_pow]
  exact tendsto_const_nhds
abbrev ComplexPowerLimitsAreZeroOrOne := exercise_6_9_limit

theorem exercise_6_9 (z : ℂ) : (∃ w, Tendsto (fun n : ℕ => z^(n+1)) atTop (𝓝 w)) ↔
    ‖z‖ < 1 ∨ z = 1 := by
  constructor
  · rintro ⟨w, limit⟩
    exact ((exercise_6_9_limit z w).mp limit).imp And.left And.left
  rintro (small | one)
  · exact ⟨0, (exercise_6_9_limit z 0).mpr (Or.inl ⟨small, rfl⟩)⟩
  exact ⟨1, (exercise_6_9_limit z 1).mpr (Or.inr ⟨one, rfl⟩)⟩
abbrev ComplexPowerConvergenceDomain := exercise_6_9

end OSearcoid.MetricSpaces.Chapter06
