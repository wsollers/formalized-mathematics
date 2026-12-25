import Tao.Analysis2.Chapter04.RecenteringBounds
import Tao.Analysis2.Chapter04.BinomialRows

/-! Exercise 4.2.8(f), PDF 86. Choose a positive radius at each point. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

variable {a b r s x : ℝ} {E : Set ℝ} {f : ℝ → ℝ} {c : ℕ → ℝ}

theorem exercise_4_2_8_f (h : Expansion E f a r c) (hb : b ∈ centered a r) :
    RealAnalyticAt E f b := by
  have hpos := sub_pos.mpr (memCentered.mp hb)
  have hs : centered b (r-|b-a|) ⊆ centered a r := by
    intro x hx
    apply memCentered.mpr
    exact (abs_sub_le x b a).trans_lt (by linarith [memCentered.mp hx])
  exact ⟨_,shiftedCoefficients c a b,expansionOfSums hpos (hs.trans h.2.1)
    (fun x hx => (exercise_4_2_8_e h hs hx).2)⟩

abbrev AnalyticAtEveryInteriorCenter := @exercise_4_2_8_f

end

end Tao.Analysis2.Chapter04
