import Tao.Analysis2.Chapter04.ExponentialLaws

/-! Definition 4.5.3 (PDF 93). Evaluate the exponential defined
by its ordered series at the real number one. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

def definition_4_5_3 := seriesExp 1

abbrev eulerNumber := definition_4_5_3

theorem eulerPositive : 0 < eulerNumber := seriesExpPositive 1

lemma expTermsAtOne : expTerms 1 = reciprocalFactorial := by
  funext n
  rw [expTerms, one_pow, reciprocalFactorial]

/-- The partial sums start with 1/0! and converge to exp(1). -/
theorem definition_4_5_3_sum : NumericalSeriesSumsTo reciprocalFactorial eulerNumber := by
  rw [← expTermsAtOne]
  exact exponentialSum 1

abbrev EulerNumberSeries := definition_4_5_3_sum

theorem reciprocalFactorialSummable : Summable reciprocalFactorial := by
  rw [← expTermsAtOne]
  exact summableOfAbsoluteSeries (exponentialAbsolute 1)

/-- Splitting off any finite number of terms leaves the same sum. -/
lemma eulerSeriesSplit (N : ℕ) :
    (∑ k ∈ Finset.range N, reciprocalFactorial k) +
      (∑' k, reciprocalFactorial (k+N)) = eulerNumber := by
  rw [reciprocalFactorialSummable.sum_add_tsum_nat_add]
  exact tendsto_nhds_unique reciprocalFactorialSummable.hasSum.tendsto_sum_nat
    definition_4_5_3_sum

end

end Tao.Analysis2.Chapter04
