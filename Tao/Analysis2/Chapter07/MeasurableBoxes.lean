import Tao.Analysis2.Chapter07.HalfSpaces
import Tao.Analysis2.Chapter07.MeasurableOperations

/-! Lemma 7.4.4(e) and Exercise 7.4.4. Translate the coordinate
half-spaces and take complements and finite intersections. -/

namespace Tao.Analysis2.Chapter07

noncomputable section
open Set

variable {n : ℕ} [NeZero n]

theorem shiftedHalfSpaces (i : Fin n) (a : ℝ) :
    Lebesgue {x : Coordinates n | a < x i} ∧ Lebesgue {x : Coordinates n | x i < a} := by
  have hp : translate (fun _ => a) (positiveHalf i) = {x | a < x i} := by
    ext x
    rw [translatedPoint]
    change 0 < -a + x i ↔ a < x i
    constructor <;> intro h <;> linarith
  have hn : translate (fun _ => a) (negativeHalf i) = {x | x i < a} := by
    ext x
    rw [translatedPoint]
    change -a + x i < 0 ↔ x i < a
    constructor <;> intro h <;> linarith
  rw [← hp,← hn]
  exact ⟨(lemma_7_4_4_b _ (remark_7_4_3 i).1).1,(lemma_7_4_4_b _ (remark_7_4_3 i).2).1⟩

theorem lemma_7_4_4_e (B : BoxData n) : Lebesgue (inside B) ∧ Lebesgue (closedBox B) := by
  have ho : inside B = ⋂ i, ({x : Coordinates n | B.lo i < x i} ∩
      {x : Coordinates n | x i < B.hi i}) := by
    ext x
    simp [inside]
  have hc : closedBox B = ⋂ i, ({x : Coordinates n | x i < B.lo i}ᶜ ∩
      {x : Coordinates n | B.hi i < x i}ᶜ) := by
    ext x
    simp only [closedBox,mem_Icc,Pi.le_def,mem_iInter,mem_inter_iff,mem_compl_iff,
      mem_setOf_eq,not_lt,forall_and]
  rw [ho,hc]
  exact ⟨(lemma_7_4_4_d _ fun i => (lemma_7_4_4_c
    (shiftedHalfSpaces i _).1 (shiftedHalfSpaces i _).2).1).2,
    (lemma_7_4_4_d _ fun i => (lemma_7_4_4_c
      (lemma_7_4_4_a (shiftedHalfSpaces i _).2)
      (lemma_7_4_4_a (shiftedHalfSpaces i _).1)).1).2⟩

abbrev OpenAndClosedBoxesMeasurable := @lemma_7_4_4_e

theorem lemma_7_4_4 (n : ℕ) [NeZero n] :
    p160_l04 (Lebesgue (n := n)) ∧ p160_l53 (Lebesgue (n := n)) outer ∧
    (∀ E F : Set (Coordinates n), Lebesgue E → Lebesgue F →
      Lebesgue (E ∩ F) ∧ Lebesgue (E ∪ F)) ∧
    p160_l05 (Lebesgue (n := n)) ∧
    (∀ B : BoxData n, Lebesgue (inside B) ∧ Lebesgue (closedBox B)) ∧
    (∀ E : Set (Coordinates n), outer E = 0 → Lebesgue E) :=
  ⟨fun _ => lemma_7_4_4_a,fun x _ => lemma_7_4_4_b x,fun _ _ => lemma_7_4_4_c,
    fun A => lemma_7_4_4_d A,lemma_7_4_4_e,fun _ => lemma_7_4_4_f⟩

abbrev MeasurableSetProperties := @lemma_7_4_4
abbrev exercise_7_4_4 := @lemma_7_4_4
abbrev VerifyMeasurableSetProperties := @exercise_7_4_4

end

end Tao.Analysis2.Chapter07
