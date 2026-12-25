import Tao.Analysis2.Chapter04.BinomialRows

/-! Exercise 4.2.8(f), PDF 86. Choose a positive radius at each point. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

variable {a b r s x : ℝ} {E : Set ℝ} {f : ℝ → ℝ} {c : ℕ → ℝ}

theorem exercise_4_2_8_f (h : Expansion E f a r c) (hb : b ∈ centered a r) :
    RealAnalyticAt E f b := by
  have positive : 0 < r - |b-a| := sub_pos.mpr (memCentered.mp hb)
  have nested : centered b (r - |b-a|) ⊆ centered a r := by
    intro x inside
    apply memCentered.mpr
    calc
      |x-a| ≤ |x-b| + |b-a| := abs_sub_le x b a
      _ < r := (lt_sub_iff_add_lt.mp (memCentered.mp inside))
  refine ⟨r - |b-a|, shiftedCoefficients c a b,
    expansionOfSums positive (nested.trans h.2.1) ?_⟩
  intro x inside
  exact (exercise_4_2_8_e h nested inside).2

abbrev AnalyticAtEveryInteriorCenter := @exercise_4_2_8_f

end

end Tao.Analysis2.Chapter04
