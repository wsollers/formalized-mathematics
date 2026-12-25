import Tao.Analysis2.Chapter04.FiniteSummationByParts
import Tao.Analysis2.Chapter04.NestedExpansions
import Tao.Analysis2.Chapter04.ReciprocalExpansion

/-! Abel’s theorem (PDF 87–88). Subtract the endpoint sum D from the
partial sum of the first N coefficients, including the empty sum. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Filter Topology

variable {d : ℕ → ℝ} {D y : ℝ}

def remainder (d : ℕ → ℝ) (D : ℝ) (N : ℕ) := (∑ n ∈ Finset.range N, d n) - D

theorem p087_l81 (hd : NumericalSeriesSumsTo d D) :
    remainder d D 0 = -D ∧ Tendsto (remainder d D) atTop (𝓝 0) ∧
    ∀ n, d n = remainder d D (n+1) - remainder d D n := by
  refine ⟨by simp [remainder], ?_, fun n => ?_⟩
  · have limit := hd.sub_const D
    rw [sub_self] at limit
    exact limit
  · rw [remainder, remainder, Finset.sum_range_succ]
    ring

abbrev EndpointRemainders := @p087_l81

/-- On the open interval the absolute terms are bounded by a
constant multiple of a convergent geometric series. -/
theorem abelInteriorSum (hd : NumericalSeriesSumsTo d D) (hy : |y| < 1) :
    NumericalSeriesSumsTo (terms 0 d y) (PowerSeriesSum 0 d y) := by
  obtain ⟨M, _, bound⟩ := boundedNumericalTerms (u := d) ⟨D, hd⟩
  have geometric : NumericalSeriesSumsTo (fun n => M * |y|^n) (M * (1/(1-|y|))) := by
    simpa only [Finset.mul_sum] using
      (orderedGeometricSum (q := |y|) (by rwa [abs_abs])).const_mul M
  have absolute : Chapter03.AbsolutelyConvergentNumericalSeries (terms 0 d y) := by
    apply orderedSeriesComparison _ ⟨_, geometric⟩
    intro n
    rw [abs_abs, terms, PowerTerm, definition_4_1_1, sub_zero, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_right (bound n) (by positivity)
  exact orderedPowerSeriesSum (numericalConvergenceOfAbsolute absolute)

theorem p088_l12 (hd : NumericalSeriesSumsTo d D) (hy : |y| < 1) :
    NumericalSeriesSumsTo (fun n => remainder d D (n+1) * (y^(n+1)-y^n))
      (D - PowerSeriesSum 0 d y) := by
  obtain ⟨initial, limit, difference⟩ := p087_l81 hd
  have series := abelInteriorSum hd hy
  have rewriteTerms : terms 0 d y = fun n => (remainder d D (n+1) - remainder d D n) * y^n := by
    funext n
    rw [terms, PowerTerm, definition_4_1_1, sub_zero, ← difference]
  rw [rewriteTerms] at series
  have result := lemma_4_3_2 limit (tendsto_pow_atTop_nhds_zero_iff.mpr hy) series
  simp only [initial, zero_mul, pow_zero, mul_one, zero_sub, neg_neg] at result
  exact result

abbrev AbelRemainderSeries := @p088_l12

def weight (y : ℝ) (n : ℕ) := y^n - y^(n+1)

theorem weightNonneg (hy : y ∈ Set.Ico (0:ℝ) 1) (n : ℕ) : 0 ≤ weight y n := by
  rw [weight, pow_succ]
  exact sub_nonneg.mpr (mul_le_of_le_one_right (pow_nonneg hy.1 n) hy.2.le)

/-- Keep the initial power after the last term of the finite telescoping
sum tends to zero. Starting at N + 1 leaves the tail used on PDF 88. -/
theorem p088_l78 (hy : |y| < 1) (N : ℕ) :
    NumericalSeriesSumsTo (fun n => weight y (N+n)) (y^N) := by
  have powers := (tendsto_pow_atTop_nhds_zero_iff.mpr hy).comp (tendsto_add_atTop_nat N)
  have limit := powers.const_sub (y^N)
  rw [sub_zero] at limit
  apply limit.congr
  intro k
  change y^N - y^(k+N) = ∑ n ∈ Finset.range k, weight y (N+n)
  induction k with
  | zero => simp
  | succ k previous =>
    rw [Finset.sum_range_succ, ← previous, weight, Nat.add_comm N k,
      show k+1+N = k+N+1 by omega]
    ring

abbrev TelescopingAbelWeights := @p088_l78

theorem scaledAbelTail (hy : |y| < 1) (N : ℕ) (ε : ℝ) :
    NumericalSeriesSumsTo (fun n => ε * weight y (N+1+n)) (ε*y^(N+1)) := by
  simpa only [Finset.mul_sum] using (p088_l78 hy (N+1)).const_mul ε

end

end Tao.Analysis2.Chapter04
