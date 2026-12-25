import Tao.Analysis2.Chapter04.AbelRemainders
import Tao.Analysis2.Chapter04.ShiftedCoefficients

/-! Abel's theorem (PDF 87–89). Normalize at one and bound the remainder by
the series of absolute values. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Filter Topology

variable {d : ℕ → ℝ} {D y : ℝ}

def weightedError (d : ℕ → ℝ) (D y : ℝ) (n : ℕ) :=
  |remainder d D (n+1)| * weight y n

def errorTotal (d : ℕ → ℝ) (D y : ℝ) := ∑' n, weightedError d D y n

theorem p088_l32 (hd : NumericalSeriesSumsTo d D) (hy : y ∈ Ico (0:ℝ) 1) :
    NumericalSeriesSumsTo (weightedError d D y) (errorTotal d D y) ∧
      |PowerSeriesSum 0 d y - D| ≤ errorTotal d D y := by
  have inside : |y| < 1 := by rw [abs_of_nonneg hy.1]; exact hy.2
  -- The null sequence of remainders is bounded. Compare against the
  -- telescoping series to justify summing the absolute values.
  obtain ⟨M, upper⟩ := (p087_l81 hd).2.1.abs.bddAbove_range
  have bound (n : ℕ) : |remainder d D n| ≤ M := upper ⟨n, rfl⟩
  have majorant : NumericalSeriesSumsTo (fun n => M * weight y n) M := by
    simpa only [Finset.mul_sum, zero_add, pow_zero, mul_one] using
      (p088_l78 inside 0).const_mul M
  have absolute : Chapter03.AbsolutelyConvergentNumericalSeries (weightedError d D y) := by
    apply orderedSeriesComparison _ ⟨_, majorant⟩
    intro n
    rw [abs_abs, weightedError, abs_of_nonneg (mul_nonneg (abs_nonneg _) (weightNonneg hy n))]
    exact mul_le_mul_of_nonneg_right (bound _) (weightNonneg hy n)
  have total : NumericalSeriesSumsTo (weightedError d D y) (errorTotal d D y) :=
    (summableOfAbsoluteSeries absolute).hasSum.tendsto_sum_nat
  refine ⟨total, ?_⟩
  have absoluteTerms : weightedError d D y =
      fun n => |remainder d D (n+1) * (y^(n+1)-y^n)| := by
    funext n
    rw [weightedError, abs_mul, abs_sub_comm (y^(n+1)),
      abs_of_nonneg (show 0 ≤ y^n-y^(n+1) from weightNonneg hy n), weight]
  rw [absoluteTerms] at total
  rw [abs_sub_comm]
  -- Apply the triangle inequality before taking the two limits.
  exact le_of_tendsto_of_tendsto (p088_l12 hd inside).abs total
    (Eventually.of_forall fun n => Finset.abs_sum_le_sum_abs _ (Finset.range n))

abbrev AbsoluteAbelEstimate := @p088_l32

/-- Fix the cutoff before choosing y. Compare each finite tail to the
weighted geometric sum, then let its length tend to infinity. -/
theorem p089_l03 {ε : ℝ} (hd : NumericalSeriesSumsTo d D) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ y ∈ Ico (0:ℝ) 1,
      errorTotal d D y ≤ (∑ n ∈ Finset.range (N+1), weightedError d D y n) + ε*y^(N+1) := by
  obtain ⟨N, small⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp (p087_l81 hd).2.1 ε hε)
  refine ⟨N, fun y hy => ?_⟩
  have inside : |y| < 1 := by rw [abs_of_nonneg hy.1]; exact hy.2
  have total := (p088_l32 hd hy).1.comp (tendsto_add_atTop_nat (N+1))
  have estimate := (scaledAbelTail inside N ε).const_add
    (∑ n ∈ Finset.range (N+1), weightedError d D y n)
  apply le_of_tendsto_of_tendsto total estimate
  refine Eventually.of_forall fun k => ?_
  change (∑ n ∈ Finset.range (k+(N+1)), weightedError d D y n) ≤
    (∑ n ∈ Finset.range (N+1), weightedError d D y n) +
      ∑ i ∈ Finset.range k, ε * weight y (N+1+i)
  rw [Nat.add_comm k (N+1), Finset.sum_range_add]
  apply add_le_add_right
  refine Finset.sum_le_sum fun i _ => ?_
  have bound := small (N+1+i+1) (by omega)
  rw [Real.dist_eq, sub_zero] at bound
  exact mul_le_mul_of_nonneg_right bound.le (weightNonneg hy _)

abbrev FiniteAbelErrorAndTail := @p089_l03

/-- Each fixed weight tends to zero at one. There are only N + 1
terms before the tail, so the limit passes through the finite sum. -/
theorem p089_l11 (d : ℕ → ℝ) (D : ℝ) (N : ℕ) (ε : ℝ) :
    Tendsto (fun y => (∑ n ∈ Finset.range (N+1), weightedError d D y n) + ε*y^(N+1))
      (𝓝 (1:ℝ)) (𝓝 ε) := by
  have powers (n : ℕ) : Tendsto (fun y : ℝ => y^n) (𝓝 1) (𝓝 1) := by
    simpa using (tendsto_id (x := 𝓝 (1:ℝ))).pow n
  have term (n : ℕ) : Tendsto (fun y => weightedError d D y n) (𝓝 1) (𝓝 0) := by
    simpa only [weightedError, weight, sub_self, mul_zero] using
      ((powers n).sub (powers (n+1))).const_mul |remainder d D (n+1)|
  have initial := tendsto_finsetSum (Finset.range (N+1)) (fun n _ => term n)
  simpa only [Finset.sum_const_zero, zero_add, mul_one] using
    initial.add ((powers (N+1)).const_mul ε)

abbrev FiniteAbelErrorLimit := p089_l11

/-- The displayed upper limit on PDF 89 is at most the tolerance
used to choose the cutoff. -/
theorem abelUpperLimitBound {ε : ℝ} (hd : NumericalSeriesSumsTo d D) (positive : 0 < ε) :
    limsup (errorTotal d D) (𝓝[Ico (0:ℝ) 1] 1) ≤ ε := by
  haveI := right_nhdsWithin_Ico_neBot (show (0:ℝ) < 1 by norm_num)
  obtain ⟨N, bound⟩ := p089_l03 hd positive
  have limit := (p089_l11 d D N ε).mono_left (nhdsWithin_le_nhds (s := Ico (0:ℝ) 1))
  have lower : IsBoundedUnder (· ≥ ·) (𝓝[Ico (0:ℝ) 1] 1) (errorTotal d D) := by
    refine ⟨0, eventually_map.mpr ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (abs_nonneg _).trans (p088_l32 hd hy).2
  refine le_trans ?_ limit.limsup_eq.le
  apply limsup_le_limsup _ lower.isCoboundedUnder_le limit.isBoundedUnder_le
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact bound y hy

/-- With tolerance one, the finite sum and tail estimate is bounded
near one. This justifies treating the upper limit as a real number. -/
lemma abelErrorBoundedAbove (hd : NumericalSeriesSumsTo d D) :
    IsBoundedUnder (· ≤ ·) (𝓝[Ico (0:ℝ) 1] 1) (errorTotal d D) := by
  obtain ⟨N, bound⟩ := p089_l03 hd zero_lt_one
  have limit := (p089_l11 d D N 1).mono_left (nhdsWithin_le_nhds (s := Ico (0:ℝ) 1))
  apply limit.isBoundedUnder_le.mono_le
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact bound y hy

theorem p089_l20_limsup (hd : NumericalSeriesSumsTo d D) :
    limsup (errorTotal d D) (𝓝[Ico (0:ℝ) 1] 1) = 0 := by
  haveI := right_nhdsWithin_Ico_neBot (show (0:ℝ) < 1 by norm_num)
  apply le_antisymm
  · -- A positive upper limit would exceed a permissible tolerance.
    by_contra! positive
    obtain ⟨ε, positiveTolerance, smaller⟩ := exists_between positive
    exact smaller.not_ge (abelUpperLimitBound hd positiveTolerance)
  · have nonnegative : ∀ᶠ y in 𝓝[Ico (0:ℝ) 1] 1, 0 ≤ errorTotal d D y := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (abs_nonneg _).trans (p088_l32 hd hy).2
    exact le_limsup_of_frequently_le nonnegative.frequently (abelErrorBoundedAbove hd)

abbrev AbsoluteAbelErrorUpperLimit := @p089_l20_limsup

/-- By nonnegativity, a zero upper limit forces the ordinary limit
of the weighted absolute error to be zero (PDF 88–89). -/
theorem p089_l20 (hd : NumericalSeriesSumsTo d D) :
    Tendsto (errorTotal d D) (𝓝[Ico (0:ℝ) 1] 1) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε positive
  have small := eventually_lt_of_limsup_lt ((p089_l20_limsup hd).trans_lt positive)
    (abelErrorBoundedAbove hd)
  filter_upwards [self_mem_nhdsWithin, small] with y hy bound
  have nonnegative := (abs_nonneg _).trans (p088_l32 hd hy).2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg nonnegative]
  exact bound

abbrev AbsoluteAbelErrorTendsToZero := @p089_l20

end

end Tao.Analysis2.Chapter04
