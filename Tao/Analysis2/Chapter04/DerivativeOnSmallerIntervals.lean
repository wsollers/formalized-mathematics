import Tao.Analysis2.Chapter04.PowerSeriesMTest
import Tao.Analysis2.Chapter03.DerivativeComparison

/-! Theorem 4.1.6(d), Exercise 4.1.1(d) (PDF 80–81). Compare the derivatives
with the original series at a slightly larger radius. Apply Theorem 3.7.1
to the finite sums with the constant term as base value. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Chapter01 Chapter02 Chapter03 Filter Topology Set
open scoped ENNReal

variable {a x r s : ℝ} {c : ℕ → ℝ}

def derivativeCoefficients (c : ℕ → ℝ) (n : ℕ) := ((n+1:ℕ):ℝ) * c (n+1)

theorem derivativePowerBound (hr : 0 ≤ r) (hs : r < s) (n : ℕ) :
    (s-r)*((n+1:ℕ):ℝ)*r^n ≤ s^(n+1) - r^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have previous := mul_le_mul_of_nonneg_right ih hr
    have extra := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hs.le (n+1)) (sub_nonneg.mpr hs.le)
    rw [Nat.cast_succ, pow_succ s (n+1), pow_succ r (n+1)]
    rw [mul_assoc _ (r^n) r, ← pow_succ r n] at previous
    linarith

private lemma scaledTail {u : ℕ → ℝ} (converges : NumericalSeriesConverges u) (k : ℝ) :
    NumericalSeriesConverges (fun i => k * u (i+1)) := by
  obtain ⟨L, limit⟩ := converges
  refine ⟨k * (L - u 0), ?_⟩
  have shifted := limit.comp (tendsto_add_atTop_nat 1)
  apply ((shifted.sub_const (u 0)).const_mul k).congr'
  filter_upwards with n
  simp only [Function.comp_apply, Finset.sum_range_succ', add_sub_cancel_right, Finset.mul_sum]

theorem derivativeSeriesAbsolute (a : ℝ) (hr : 0 ≤ r) (hR : ENNReal.ofReal r < Radius c) :
    AbsolutelyConvergentNumericalSeries (terms a (derivativeCoefficients c) (a+r)) := by
  obtain ⟨s, _, above, below⟩ := ENNReal.lt_iff_exists_real_btwn.mp hR
  obtain ⟨larger, positive⟩ := ENNReal.ofReal_lt_ofReal_iff'.mp above
  have original : AbsolutelyConvergentNumericalSeries (terms a c (a+s)) :=
    theorem_4_1_6_b (by rwa [add_sub_cancel_left, abs_of_pos positive])
  have majorant := scaledTail (u := fun i => |terms a c (a+s) i|) original (s-r)⁻¹
  apply orderedSeriesComparison _ majorant
  intro n
  rw [abs_abs]
  change |((n+1:ℕ):ℝ)*c (n+1)*(a+r-a)^n| ≤ (s-r)⁻¹ * |c (n+1)*(a+s-a)^(n+1)|
  rw [add_sub_cancel_left, add_sub_cancel_left, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (pow_nonneg hr _),
    abs_of_nonneg (pow_nonneg positive.le _), le_inv_mul_iff₀ (sub_pos.mpr larger)]
  have bound := (derivativePowerBound hr larger n).trans (sub_le_self _ (pow_nonneg hr _))
  linarith [mul_le_mul_of_nonneg_left bound (abs_nonneg (c (n+1)))]

def powerPartial (a : ℝ) (c : ℕ → ℝ) (n : ℕ) (x : ℝ) :=
  ∑ i ∈ Finset.range n, terms a c x i

theorem partialSlope (a : ℝ) (c : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (powerPartial a c (n+1)) (powerPartial a (derivativeCoefficients c) n x) x := by
  induction n with
  | zero =>
    have constant : powerPartial a c (0+1) = fun _ => c 0 := by
      funext t
      simp [powerPartial, terms, PowerTerm, definition_4_1_1]
    rw [constant, powerPartial, Finset.sum_range_zero]
    exact hasDerivAt_const x (c 0)
  | succ n ih =>
    have term : HasDerivAt (PowerTerm a c (n+1)) (PowerTerm a (derivativeCoefficients c) n x) x := by
      apply HasDerivAt.congr_deriv ((((hasDerivAt_id' x).sub_const a).fun_pow (n+1)).const_mul (c (n+1)))
      simp [PowerTerm, definition_4_1_1, derivativeCoefficients]
      ring
    rw [show powerPartial a c (n+1+1) = powerPartial a c (n+1) + PowerTerm a c (n+1) from
      funext fun t => Finset.sum_range_succ (terms a c t) (n+1)]
    exact (ih.add term).congr_deriv (Finset.sum_range_succ (terms a (derivativeCoefficients c) x) n).symm

theorem closedPowerSeriesDerivative (hr : 0 < r) (hR : ENNReal.ofReal r < Radius c) (a : ℝ) :
    IntervalPrimitive (a-r) (a+r) (PowerSeriesSum a (derivativeCoefficients c))
      (PowerSeriesSum a c) := by
  have uniform := (powerSeriesMTest hr.le (derivativeSeriesAbsolute a hr.le hR)).1
  have primitives (n : ℕ) (_ : 0 < n) : IntervalPrimitive (a-r) (a+r)
      (powerPartial a (derivativeCoefficients c) n) (powerPartial a c (n+1)) :=
    fun x hx => ⟨segmentAccumulation (by linarith) hx, (partialSlope _ _ _ _).hasDerivWithinAt⟩
  have continuous (n : ℕ) (_ : 0 < n) : ContinuousOn (powerPartial a (derivativeCoefficients c) n)
      (Icc (a-r) (a+r)) := by
    unfold powerPartial terms PowerTerm definition_4_1_1
    fun_prop
  have center : ConvergesIn RealDistance 1 (fun n => powerPartial a c (n+1) a) (c 0) :=
    convergenceBridge.mpr ((p079_l25 a c).1.comp (tendsto_add_atTop_nat 1))
  obtain ⟨limit, derivative⟩ := theorem_3_7_1 primitives continuous
    (g := PowerSeriesSum a (derivativeCoefficients c)) uniform
    (show a ∈ Icc (a-r) (a+r) by constructor <;> linarith) center
  intro x hx
  refine ⟨(derivative x hx).1, (derivative x hx).2.congr_of_mem ?_ hx⟩
  intro y hy
  have original := remark_3_5_3.mp (p065_l59 (theorem_4_1_6_c_uniform a hr hR).1) ⟨y, hy⟩
  have anchored := convergenceBridge.mp (exercise_3_2_2_a example_1_1_4 limit ⟨y, hy⟩)
  exact tendsto_nhds_unique (original.comp (tendsto_add_atTop_nat 1)) anchored

theorem theorem_4_1_6_d (hx : x ∈ convergenceInterval a c) :
    HasDerivAt (PowerSeriesSum a c) (PowerSeriesSum a (derivativeCoefficients c) x) x := by
  obtain ⟨r, positive, below, inside⟩ := smallerRadius hx
  have derivative := closedPowerSeriesDerivative positive below a x (Ioo_subset_Icc_self inside)
  exact derivative.2.hasDerivAt (Icc_mem_nhds inside.1 inside.2)

abbrev DifferentiatePowerSeries := @theorem_4_1_6_d
abbrev exercise_4_1_1_d := @theorem_4_1_6_d
abbrev VerifyDifferentiatePowerSeries := @exercise_4_1_1_d

/-- The endpoints of the smaller closed interval are themselves
interior to the full convergence interval. Hence the uniform limit is
the ordinary derivative on the entire smaller interval. -/
theorem theorem_4_1_6_d_uniform (a : ℝ) (hr : 0 < r) (hR : ENNReal.ofReal r < Radius c) :
    SeriesOnInterval (a-r) (a+r) (indexedPowers a (derivativeCoefficients c))
      (deriv (PowerSeriesSum a c)) := by
  have uniform := (powerSeriesMTest hr.le (derivativeSeriesAbsolute a hr.le hR)).1
  have same : (fun x : ↥(Icc (a-r) (a+r)) => deriv (PowerSeriesSum a c) x) =
      fun x : ↥(Icc (a-r) (a+r)) => PowerSeriesSum a (derivativeCoefficients c) x := by
    funext x
    have distance : |x.val-a| ≤ r := abs_le.mpr
      ⟨by linarith [x.property.1], by linarith [x.property.2]⟩
    have inside : x.val ∈ convergenceInterval a c :=
      (ENNReal.ofReal_le_ofReal distance).trans_lt hR
    exact (theorem_4_1_6_d inside).deriv
  unfold SeriesOnInterval
  rw [same]
  exact uniform

abbrev UniformDerivativePowerSeries := @theorem_4_1_6_d_uniform
abbrev exercise_4_1_1_d_uniform := @theorem_4_1_6_d_uniform
abbrev VerifyUniformDerivativeSeries := @exercise_4_1_1_d_uniform

end

end Tao.Analysis2.Chapter04
