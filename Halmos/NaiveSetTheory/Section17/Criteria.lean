import Halmos.NaiveSetTheory.Section17.AppendTop
import Mathlib.Order.Extension.Linear

/-! Segment criteria, well ordering and choice, and linear extensions. -/
namespace Halmos.NaiveSetTheory.Section17
universe u

theorem WellOrderedSegments {α : Type u} [PartialOrder α] [WellOrderedSet α] (a : α) :
    WellOrderedSet (Set.Iio a) := (Subtype.relEmbedding (· < ·) (· ∈ Set.Iio a)).isWellOrder
theorem exercise_P077L026 {α : Type u} [LinearOrder α] :
    WellOrderedSet α ↔ ∀ a : α, WellOrderedSet (Set.Iio a) := by
  classical
  constructor
  · intro h; letI := h; exact WellOrderedSegments
  · intro h
    apply WellOrderedSetBridge.mpr
    intro E hE
    obtain ⟨e,he⟩ := hE
    let F : Set (Set.Iio e) := {x | x.val ∈ E}
    by_cases hF : F.Nonempty
    · obtain ⟨a,ha⟩ := WellOrderedSetBridge.mp (h e) F hF
      refine ⟨a.val,ha.1,fun b hb => ?_⟩
      by_cases hbe : b < e
      · exact ha.2 (show (⟨b,hbe⟩ : Set.Iio e) ∈ F from hb)
      · exact a.property.le.trans (le_of_not_gt hbe)
    · refine ⟨e,he,fun b hb => ?_⟩
      by_contra hn
      exact hF ⟨⟨b,lt_of_not_ge hn⟩,hb⟩
abbrev TotalWellOrderIffSegmentsWellOrdered := @exercise_P077L026

theorem prose_candidate_P077L028 :
    IsPartialOrder Bool Eq ∧
      (∀ b : Bool, {a : Bool | a = b ∧ a ≠ b} = ∅) ∧
      (∀ b : Bool, IsWellOrder {a : Bool // a = b ∧ a ≠ b} (fun _ _ => False)) ∧
      ¬ IsWellOrder Bool (fun a b => a = b ∧ a ≠ b) := by
  refine ⟨{ refl := Eq.refl, trans := fun _ _ _ => Eq.trans, antisymm := fun _ _ h _ => h },
    by simp, ?_, ?_⟩
  · intro b
    exact {
      wf := ⟨fun x => (x.property.2 x.property.1).elim⟩
      trichotomous := fun x => (x.property.2 x.property.1).elim }
  · intro h
    have he := h.trichotomous false true (fun h => h.2 h.1) (fun h => h.2 h.1)
    exact Bool.false_ne_true he
abbrev PartialSegmentCriterionCounterexample := prose_candidate_P077L028

abbrev WellOrderingStatement : Prop := ∀ α : Type u, ∃ r : α → α → Prop, IsWellOrder α r
theorem exercise_P077L028O02 :
    (WellOrderingStatement.{u} ↔ Section16.ChoiceStatement.{u}) ∧
      (WellOrderingStatement.{u} ↔ Section16.ZornStatement.{u}) := by
  have hchoice : WellOrderingStatement.{u} ↔ Section16.ChoiceStatement.{u} := by
    constructor
    · intro h ι α A hA
      obtain ⟨r,hr⟩ := h α
      exact ⟨fun i => hr.wf.min (A i) (hA i),fun i => hr.wf.min_mem (A i) (hA i)⟩
    · intro _ α; exact WellOrdering α
  exact ⟨hchoice,hchoice.trans Section16.ZornIffChoice.symm⟩
abbrev WellOrderingIffChoice := exercise_P077L028O02
theorem prose_candidate_P077L029 {α : Type u} [PartialOrder α] :
    ∃ r : α → α → Prop, IsLinearOrder α r ∧ (· ≤ ·) ≤ r := extend_partialOrder (· ≤ ·)
abbrev PartialOrderExtendsToTotal := @prose_candidate_P077L029

end Halmos.NaiveSetTheory.Section17
