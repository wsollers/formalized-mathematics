import Tao.Analysis2.Chapter04.GeometricDerivatives
import Tao.Analysis2.Chapter04.NestedExpansions
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Exercise 4.2.8(c–d) (PDF 86). At a fixed order m, write n = i + m
and compare the translated terms with the differentiated geometric
series at the distance between the two centers. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Chapter03 Set Filter Topology

variable {a b r s ε R C : ℝ} {E : Set ℝ} {f : ℝ → ℝ} {c : ℕ → ℝ}

/-- Convergence of the ordered sums of absolute values suffices to
use the unordered sum as the value of the translated coefficient. -/
lemma summableOfAbsoluteSeries {u : ℕ → ℝ}
    (absolute : AbsolutelyConvergentNumericalSeries u) : Summable u := by
  obtain ⟨L, limit⟩ := absolute
  apply Summable.of_norm
  refine ⟨L, (hasSum_iff_tendsto_nat_of_nonneg (fun i => norm_nonneg (u i)) L).mpr ?_⟩
  simpa only [Real.norm_eq_abs] using limit

def translatedSeries (c : ℕ → ℝ) (a b : ℝ) (m i : ℕ) :=
  c (i+m) * translated a b (i+m) m

def shiftedCoefficients (c : ℕ → ℝ) (a b : ℝ) (m : ℕ) :=
  ∑' i, translatedSeries c a b m i

theorem absTranslated (a b : ℝ) (n m : ℕ) :
    |translated a b n m| = translated 0 |b-a| n m := by
  unfold translated
  rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤
    n.factorial / ((m.factorial:ℝ) * ((n-m).factorial:ℝ))),abs_pow,sub_zero]

theorem translatedSeriesComparison (hr : |b-a| < R)
    (hb : ∀ n, |c n| ≤ C*R⁻¹^n) (m : ℕ) :
    AbsolutelyConvergentNumericalSeries (translatedSeries c a b m) ∧
    |shiftedCoefficients c a b m| ≤ C * (R / (R-|b-a|)^(m+1)) := by
  have hp := (abs_nonneg _).trans_lt hr
  have hx : |b-a| ∈ Ioo (-R) R := ⟨by linarith [abs_nonneg (b-a)],hr⟩
  have majorant : NumericalSeriesSumsTo (fun i => C * binomialSeries R |b-a| m i)
      (C * (R / (R-|b-a|)^(m+1))) := by
    simpa only [NumericalSeriesSumsTo, Finset.mul_sum] using
      (exercise_4_2_7 hp hx m).1.const_mul C
  have bound (i) : |translatedSeries c a b m i| ≤ C * binomialSeries R |b-a| m i := by
    rw [translatedSeries, abs_mul, binomialSeries, ← absTranslated]
    apply le_trans (mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _))
    exact le_of_eq (by ring)
  have absolute : AbsolutelyConvergentNumericalSeries (translatedSeries c a b m) := by
    apply orderedSeriesComparison (v := fun i => C * binomialSeries R |b-a| m i)
    · intro i
      rw [abs_abs]
      exact bound i
    · exact ⟨_, majorant⟩
  have converges := (summableOfAbsoluteSeries absolute).hasSum.tendsto_sum_nat
  refine ⟨absolute, le_of_tendsto_of_tendsto converges.abs majorant ?_⟩
  refine Eventually.of_forall fun n => ?_
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => bound i)

theorem exercise_4_2_8_c (h : Expansion E f a r c) (hd : |b-a| < r) (m : ℕ) :
    AbsolutelyConvergentNumericalSeries (translatedSeries c a b m) ∧
    NumericalSeriesSumsTo (translatedSeries c a b m) (shiftedCoefficients c a b m) := by
  obtain ⟨R, above, below⟩ := exists_between hd
  obtain ⟨C, _, bound⟩ := exercise_4_2_8_b h (sub_pos.mpr below)
    (show r-R < r by linarith [abs_nonneg (b-a)])
  rw [sub_sub_cancel] at bound
  have absolute := (translatedSeriesComparison above bound m).1
  exact ⟨absolute, (summableOfAbsoluteSeries absolute).hasSum.tendsto_sum_nat⟩

abbrev TranslatedCoefficientsExist := @exercise_4_2_8_c

theorem exercise_4_2_8_d (h : Expansion E f a r c) (hs : centered b s ⊆ centered a r)
    (hε : 0 < ε) (he : ε < s) :
    ∃ C > 0, ∀ m, |shiftedCoefficients c a b m| ≤ C * (s-ε)⁻¹^m := by
  have displacement := (exercise_4_2_8_a (hε.trans he) hs).1
  rw [abs_sub_comm] at displacement
  have innerPositive := sub_pos.mpr he
  have outer : ε < r := by linarith [abs_nonneg (b-a)]
  have outerPositive := sub_pos.mpr outer
  have denominator : s-ε ≤ r-ε-|b-a| := by linarith
  have inside : |b-a| < r-ε := by linarith
  obtain ⟨C, positive, bound⟩ := exercise_4_2_8_b h hε outer
  refine ⟨C*(r-ε)/(s-ε), by positivity, fun m => ?_⟩
  calc
    _ ≤ C * ((r-ε)/(r-ε-|b-a|)^(m+1)) :=
      (translatedSeriesComparison inside bound m).2
    _ ≤ C * ((r-ε)/(s-ε)^(m+1)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left outerPositive.le (by positivity)
        (pow_le_pow_left₀ innerPositive.le denominator _)) positive.le
    _ = _ := by
      rw [pow_succ, inv_pow]
      field_simp

abbrev TranslatedCoefficientBound := @exercise_4_2_8_d

end

end Tao.Analysis2.Chapter04
