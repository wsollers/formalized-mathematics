import Halmos.NaiveSetTheory.Section17.Unions
import Mathlib.Order.Cofinal
import Mathlib.SetTheory.Cardinal.Order

/-! A cofinal subset well ordered by the inherited linear order. -/
namespace Halmos.NaiveSetTheory.Section17
universe u
variable {α : Type u}

abbrev exercise_P076L034 [Preorder α] (A : Set α) := IsCofinal A
abbrev CofinalSubset := @exercise_P076L034
theorem prose_candidate_P076L036 [LinearOrder α] :
    ∃ A : Set α, IsCofinal A ∧ WellOrderedSet A := by
  let S : Set α := {a | ∀ b, WellOrderingRel b a → b < a}
  refine ⟨S,isCofinal_setOf_imp_lt WellOrderingRel,WellOrderedSetBridge.mpr ?_⟩
  intro E hE
  obtain ⟨x,hx⟩ := hE
  obtain ⟨a,⟨aS,haE,rfl⟩,hmin⟩ := WellOrderingRel.isWellOrder.wf.has_min (Subtype.val '' E)
    ⟨x.val,⟨x,hx,rfl⟩⟩
  refine ⟨aS,haE,fun b hb => ?_⟩
  by_contra hn
  have hba : b.val < aS.val := lt_of_not_ge hn
  rcases trichotomous_of WellOrderingRel aS.val b.val with hab | he | hba'
  · exact (not_lt_of_ge (b.property aS.val hab).le) hba
  · exact (ne_of_lt hba) he.symm
  · exact hmin b.val ⟨b,hb,rfl⟩ hba'
abbrev TotalOrderHasCofinalWellOrderedSubset := @prose_candidate_P076L036

end Halmos.NaiveSetTheory.Section17
