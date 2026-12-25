import Tao.Analysis2.Chapter04.PowerExpansion

/-! Exercise 4.2.8 (PDF 85–86). For a smaller open interval contained
in the original one, bound the displacement between centers. -/

namespace Tao.Analysis2.Chapter04

open Set

variable {a b r s : ℝ}

theorem exercise_4_2_8_a (hs : 0 < s) (h : centered b s ⊆ centered a r) :
    |a-b| ≤ r-s ∧ |a-b| < r := by
  have ordered : b-s < b+s := by linarith
  obtain ⟨left, right⟩ := (Ioo_subset_Ioo_iff ordered).mp h
  have displacement : |a-b| ≤ r-s := by
    apply abs_le.mpr
    constructor
    · linarith only [right]
    · linarith only [left]
  exact ⟨displacement, displacement.trans_lt (sub_lt_self r hs)⟩

abbrev DistanceBetweenCenters := @exercise_4_2_8_a

end Tao.Analysis2.Chapter04
