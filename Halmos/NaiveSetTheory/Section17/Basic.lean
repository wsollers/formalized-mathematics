import Halmos.NaiveSetTheory.Section16.Zorn
import Mathlib.Order.WithBot
import Mathlib.Order.WellFounded

/-! Well orders and their least-element characterization. -/
namespace Halmos.NaiveSetTheory.Section17
universe u
variable {α : Type u} [PartialOrder α]

abbrev prose_candidate_P074L006 (α : Type u) [PartialOrder α] := IsWellOrder α (· < ·)
abbrev WellOrderedSet := prose_candidate_P074L006
theorem WellOrderedSetBridge : WellOrderedSet α ↔
    ∀ E : Set α, E.Nonempty → ∃ a, IsLeast E a := by
  classical
  change IsWellOrder α (· < ·) ↔ _
  rw [WellFounded.isWellOrder_iff_exists_not_lt_and_eq_or_gt]
  constructor
  · intro h E hE
    obtain ⟨a,ha,hm⟩ := h E hE
    exact ⟨a,ha,fun x hx => ((hm x hx).2).elim (fun he => he.le) le_of_lt⟩
  · intro h E hE
    obtain ⟨a,ha,hm⟩ := h E hE
    refine ⟨a,ha,fun x hx => ⟨not_lt_of_ge (hm hx), ?_⟩⟩
    by_cases he : a = x
    · exact Or.inl he
    · exact Or.inr (lt_of_le_of_ne (hm hx) he)
theorem theorem_P074L009 [WellOrderedSet α] (x y : α) : x ≤ y ∨ y ≤ x := by
  rcases trichotomous_of (· < ·) x y with h | h | h
  · exact Or.inl h.le
  · exact Or.inl h.le
  · exact Or.inr h.le
abbrev WellOrderIsTotal := @theorem_P074L009
theorem theorem_P074L012 (n : ℕ) : WellOrderedSet (Fin n) := inferInstance
abbrev NaturalOrdinalWellOrdered := theorem_P074L012
theorem theorem_P074L014 : WellOrderedSet ℕ := inferInstance
abbrev OmegaWellOrdered := theorem_P074L014

end Halmos.NaiveSetTheory.Section17
