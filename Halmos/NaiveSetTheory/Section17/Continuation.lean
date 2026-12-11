import Halmos.NaiveSetTheory.Section17.Induction
import Mathlib.Order.Interval.Set.InitialSeg

/-! Continuation via Mathlib principal-segment embeddings. -/
namespace Halmos.NaiveSetTheory.Section17
universe u v
variable {α : Type u} {β : Type v} [PartialOrder α] [PartialOrder β]

abbrev definition_P075L033 (α : Type u) (β : Type v) [PartialOrder α] [PartialOrder β] := Nonempty (β <i α)
abbrev Continuation := definition_P075L033
theorem ContinuationBridge (f : β <i α) :
    Set.range f = Set.Iio f.top ∧ Set.range f ⊂ Set.univ := by
  refine ⟨f.range_eq, Set.ssubset_univ_iff.mpr ?_⟩
  intro he
  have hm : f.top ∈ Set.range f := he.symm ▸ Set.mem_univ _
  exact lt_irrefl _ (f.mem_range_iff_rel.mp hm)
theorem ContinuationIrreflexive [WellOrderedSet α] : ¬ Continuation α α :=
  fun ⟨f⟩ => f.irrefl
theorem theorem_P075L035 {a b : α} (hba : b < a) :
    Continuation (Set.Iio a) (Set.Iio b) ∧ Continuation α (Set.Iio a) ∧ Continuation α (Set.Iio b) := by
  refine ⟨⟨{
    toFun := fun x => ⟨x.val,x.property.trans hba⟩
    inj' := fun _ _ he => Subtype.ext (congrArg (fun z : Set.Iio a => z.val) he)
    map_rel_iff' := Iff.rfl
    top := ⟨b,hba⟩
    mem_range_iff_rel' := ?_ }⟩,⟨Set.principalSegIio a⟩,⟨Set.principalSegIio b⟩⟩
  intro x
  constructor
  · rintro ⟨y,rfl⟩; exact y.property
  · intro hx; exact ⟨⟨x.val,hx⟩,Subtype.ext rfl⟩
abbrev InitialSegmentsContinueEarlierSegments := @theorem_P075L035
theorem theorem_P075L037 [WellOrderedSet α] (a b : α) :
    Set.Iio a = Set.Iio b ∨ Continuation (Set.Iio a) (Set.Iio b) ∨ Continuation (Set.Iio b) (Set.Iio a) := by
  rcases trichotomous_of (· < ·) a b with h | h | h
  · exact Or.inr (Or.inr (theorem_P075L035 h).1)
  · exact Or.inl (congrArg Set.Iio h)
  · exact Or.inr (Or.inl (theorem_P075L035 h).1)
abbrev InitialSegmentsFormContinuationChain := @theorem_P075L037

end Halmos.NaiveSetTheory.Section17
