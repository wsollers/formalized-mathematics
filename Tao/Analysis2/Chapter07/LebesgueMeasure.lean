import Tao.Analysis2.Chapter07.CountableSplits
import Tao.Analysis2.Chapter07.MeasurableBoxes
import Tao.Analysis2.Chapter07.RationalBasis
import Tao.Analysis2.Chapter07.RealBoxes
import Tao.Analysis2.Chapter07.BoxCovers

/-! PDF 175. Complete the construction promised in Theorem 7.1.1.
The assignment in the thirteen axioms is the box-cover outer measure
restricted by the splitting test of Definition 7.4.1. -/

namespace Tao.Analysis2.Chapter07

noncomputable section
open Set
open scoped ENNReal

variable {n : ℕ} [NeZero n]

theorem lemma_7_4_11 : p160_l03 (Lebesgue (n := n)) := by
  refine p160_l16 (H := Lebesgue (n := n)) ?_ (fun _ h => lemma_7_4_4_a h)
  intro E h
  obtain ⟨J,hJ,B,rfl⟩ := lemma_7_4_10 h
  exact (lemma_7_4_9 (E := fun j => inside (B j)) fun j => (lemma_7_4_4_e _).1).1

abbrev OpenClosedMeasurable := @lemma_7_4_11

theorem p175_l42 : MeasureGoal (Lebesgue (n := n)) outer := by
  refine ⟨lemma_7_4_11,fun _ => lemma_7_4_4_a,fun A => lemma_7_4_4_d A,
    fun _ h => lemma_7_4_9 h,lemma_7_2_5_v,fun s _ => lemma_7_2_5_vi s,
    fun _ _ _ _ h => lemma_7_2_5_vii h,fun A _ => lemma_7_2_5_viii A,
    fun _ hm hd => (lemma_7_4_5 hm hd).2,fun A _ => lemma_7_2_5_x A,
    fun _ hm hd => (lemma_7_4_8 hm hd).2,p166_l45,fun x _ => lemma_7_4_4_b x⟩

abbrev ConstructedMeasureAxioms := @p175_l42

theorem theorem_7_1_1 (n : ℕ) [NeZero n] :
    ∃ (H : Set (Coordinates n) → Prop) (m : Set (Coordinates n) → ℝ≥0∞), MeasureGoal H m :=
  ⟨Lebesgue,outer,p175_l42⟩

abbrev ExistenceOfLebesgueMeasure := @theorem_7_1_1

theorem p159_l40 : MeasureGoal (Lebesgue (n := n)) outer ∧
    outer (inside (unitBox n)) = 1 :=
  ⟨p175_l42,p159_l22⟩

abbrev IntroductoryPropertiesOnMeasurableSets := @p159_l40

end

end Tao.Analysis2.Chapter07
