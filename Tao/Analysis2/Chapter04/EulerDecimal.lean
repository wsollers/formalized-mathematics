import Tao.Analysis2.Chapter04.EulerNumber

/-! The decimal displayed before Definition 4.5.3 (PDF 93) is correct
when rounded to eight places. Its eighth digit is not a digit of the
infinite decimal expansion. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Tao.Analysis1.Chapter07

theorem eulerDecimalBounds : 2.718281828 < eulerNumber ∧ eulerNumber < 2.718281829 := by
  have he := remark_7_2_3 reciprocalFactorialSummable.hasSum.tendsto_sum_nat
    definition_4_5_3_sum
  rw [← reciprocalFactorialSummable.sum_add_tsum_nat_add (13+1)] at he
  obtain ⟨hp,hb⟩ := exercise_4_5_2_tail (n := 13) (by decide)
  have h : 2.718281828 < (∑ i ∈ Finset.range (13+1), reciprocalFactorial i) ∧
      (∑ i ∈ Finset.range (13+1), reciprocalFactorial i) + reciprocalFactorial 13 <
        2.718281829 := by
    norm_num [Finset.sum_range_succ,reciprocalFactorial,Nat.factorial]
  exact ⟨h.1.trans ((lt_add_of_pos_right _ hp).trans_eq he),
    he.symm.trans_lt ((add_lt_add_right hb _).trans h.2)⟩

theorem p093_l10_counterexample : ¬ 2.71828183 ≤ eulerNumber := by
  linarith [eulerDecimalBounds.2]

abbrev EulerPrefixIncorrect := p093_l10_counterexample

theorem p093_l10_corrected :
    2.71828182 < eulerNumber ∧ eulerNumber < 2.71828183 ∧
      |eulerNumber - 2.71828183| < 0.000000005 := by
  rw [abs_lt]
  obtain ⟨h₁,h₂⟩ := eulerDecimalBounds
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith⟩

abbrev EulerRoundedDecimal := p093_l10_corrected

end

end Tao.Analysis2.Chapter04
