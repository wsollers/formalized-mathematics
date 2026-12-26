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

end

end Tao.Analysis2.Chapter04
