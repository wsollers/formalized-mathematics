import Tao.Analysis2.Chapter04.CotangentBound
import Tao.Analysis2.Chapter04.ExponentialSeries

/-! Lemma 4.7.3 (PDF 103). In the absence of a positive sine zero
both functions would stay positive. Integrate the cotangent derivative
bound to contradict this. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

theorem lemma_4_7_3 : ∃ x : ℝ, 0 < x ∧ Real.sin x = 0 := by
  by_contra! hn
  have hp (x : ℝ) (hx : 0 < x) : 0 < cotangent x :=
    div_pos (p103_l33 hn x hx) (p103_l37 hx (fun t ht => hn t ht.1))
  have h := p103_l43 hn zero_lt_one (hp 1 zero_lt_one)
  exact (hp _ (add_pos zero_lt_one (hp 1 zero_lt_one))).not_ge (h.trans_eq (sub_self _))

abbrev PositiveSineZeroExists := lemma_4_7_3

end

end Tao.Analysis2.Chapter04
