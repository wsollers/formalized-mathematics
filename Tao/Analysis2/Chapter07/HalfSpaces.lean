import Tao.Analysis2.Chapter07.CutBox

/-! Lemma 7.4.2, Remark 7.4.3 and Exercises 7.4.2–3.
A split into two closed boxes gives the required upper bound on
the sum of the outer measures. Subadditivity gives the reverse. -/

namespace Tao.Analysis2.Chapter07

noncomputable section
open Set
open scoped ENNReal

variable {n : ℕ} [NeZero n]

def positiveHalf (i : Fin n) : Set (Coordinates n) := {x | 0 < x i}
def negativeHalf (i : Fin n) : Set (Coordinates n) := {x | x i < 0}

theorem exercise_7_4_2 (B : BoxData n) (i : Fin n) :
    outer (inside B) =
      outer (inside B ∩ positiveHalf i) + outer (inside B \ positiveHalf i) := by
  refine le_antisymm (splitUpper _ _) ?_
  have hr : inside B ∩ positiveHalf i ⊆ closedBox (rightCut B i) :=
    fun _ hx => inRightCut hx.1 (le_of_lt hx.2)
  have hl : inside B \ positiveHalf i ⊆ closedBox (leftCut B i) :=
    fun _ hx => inLeftCut hx.1 (not_lt.mp hx.2)
  refine (add_le_add (lemma_7_2_5_vii hr) (lemma_7_2_5_vii hl)).trans_eq ?_
  rw [proposition_7_2_6,proposition_7_2_6,cutCost,corollary_7_2_7]

abbrev SplitBoxByHalfSpace := @exercise_7_4_2

theorem positiveHalfMeasurable (i : Fin n) : Lebesgue (positiveHalf i) := by
  apply measurableByBoxSplit
  intro B
  rw [← exercise_7_4_2,corollary_7_2_7]

theorem lemma_7_4_2 (d : ℕ) : Lebesgue (positiveHalf (Fin.last d)) :=
  positiveHalfMeasurable _

abbrev LastHalfSpaceMeasurable := lemma_7_4_2
abbrev exercise_7_4_3 := lemma_7_4_2
abbrev VerifyHalfSpaceTest := exercise_7_4_3

theorem remark_7_4_3 (i : Fin n) :
    Lebesgue (positiveHalf i) ∧ Lebesgue (negativeHalf i) := by
  refine ⟨positiveHalfMeasurable i,measurableByBoxSplit fun B => ?_⟩
  have hl : inside B ∩ negativeHalf i ⊆ closedBox (leftCut B i) :=
    fun _ hx => inLeftCut hx.1 (le_of_lt hx.2)
  have hr : inside B \ negativeHalf i ⊆ closedBox (rightCut B i) :=
    fun _ hx => inRightCut hx.1 (not_lt.mp hx.2)
  refine (add_le_add (lemma_7_2_5_vii hl) (lemma_7_2_5_vii hr)).trans_eq ?_
  rw [proposition_7_2_6,proposition_7_2_6,add_comm,cutCost]

abbrev CoordinateHalfSpaces := @remark_7_4_3

end

end Tao.Analysis2.Chapter07
