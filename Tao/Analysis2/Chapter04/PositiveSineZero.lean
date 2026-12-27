import Tao.Analysis2.Chapter04.CotangentBound

/-! Lemma 4.7.3 (PDF 103). If sine had no positive zero, cotangent
would remain positive. Integrating its derivative gives an upper
bound tending to minus infinity as the increment grows. -/

namespace Tao.Analysis2.Chapter04

open Filter

theorem lemma_4_7_3 : ∃ x : ℝ, 0 < x ∧ Real.sin x = 0 := by
  by_contra! noRoot
  have decreases : Tendsto (fun s => cotangent (1+s)) atTop atBot := by
    apply tendsto_atBot.mpr
    intro bound
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (cotangent 1 - bound)]
      with s positive large
    exact (p103_l43 noRoot zero_lt_one positive).trans (by linarith only [large])
  obtain ⟨s, positive, nonpositive⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (decreases.eventually (eventually_le_atBot 0))).exists
  exact (cotangentPositive noRoot (add_pos zero_lt_one positive)).not_ge nonpositive

abbrev PositiveSineZeroExists := lemma_4_7_3

end Tao.Analysis2.Chapter04
