import Tao.Analysis2.Chapter07.OuterOnLine
import Mathlib.Tactic.FinCases

/-! Example 7.2.12, PDF 167. Place each horizontal segment in a
closed box of zero height. Cover the x-axis by countably many such
segments. -/

namespace Tao.Analysis2.Chapter07

noncomputable section
open Set
open scoped ENNReal

def horizontal (a b : ℝ) : Set (Coordinates 2) :=
  {x | x 0 ∈ Icc a b ∧ x 1 = 0}

theorem horizontalOuter {a b : ℝ} (h : a ≤ b) : outer (horizontal a b) = 0 := by
  let B : BoxData 2 := ⟨![a,0],![b,0],by
    intro i
    fin_cases i
    · exact h
    · exact le_rfl⟩
  have hs : horizontal a b ⊆ closedBox B := by
    intro x hx
    constructor
    · intro i
      fin_cases i
      · exact hx.1.1
      · exact hx.2.ge
    · intro i
      fin_cases i
      · exact hx.1.2
      · exact hx.2.le
  have he := lemma_7_2_5_vii hs
  rw [proposition_7_2_6,cost,(p161_l39 B (i := 1) rfl).2,ENNReal.ofReal_zero] at he
  exact le_antisymm he bot_le

theorem example_7_2_12 :
    outerLine (Icc 0 1) = 1 ∧ outer (horizontal 0 1) = 0 :=
  ⟨p167_l53,horizontalOuter zero_le_one⟩

abbrev SegmentLengthAndArea := example_7_2_12

theorem p167_l60 : outer {x : Coordinates 2 | x 1 = 0} = 0 := by
  let A (k : ℕ) := horizontal (-(k:ℝ)) k
  have hs : {x : Coordinates 2 | x 1 = 0} ⊆ ⋃ k, A k := by
    intro x hx
    obtain ⟨k,hk⟩ := exists_nat_gt |x 0|
    exact mem_iUnion.mpr ⟨k,abs_le.mp hk.le,hx⟩
  have hzero (k) : outer (A k) = 0 :=
    horizontalOuter (neg_le_self (Nat.cast_nonneg _))
  refine le_antisymm ((lemma_7_2_5_vii hs).trans ((lemma_7_2_5_x A).trans ?_)) bot_le
  simp [hzero]

abbrev AxisPlanarNull := p167_l60

end

end Tao.Analysis2.Chapter07
