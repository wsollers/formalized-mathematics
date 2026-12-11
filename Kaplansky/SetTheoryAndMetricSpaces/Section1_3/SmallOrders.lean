import Kaplansky.SetTheoryAndMetricSpaces.Section1_3.Orders
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Perm

/-! # Section 1.3: The five orders on three points -/
set_option autoImplicit false
namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_3

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem threeElementPartialOrders :
    ∃ R : Fin 5 → PartialOrder (Fin 3),
      (∀ P : PartialOrder (Fin 3), ∃ i : Fin 5,
        Nonempty (@OrderIso (Fin 3) (Fin 3) P.toLE (R i).toLE)) ∧
      (∀ i j : Fin 5, Nonempty (@OrderIso (Fin 3) (Fin 3) (R i).toLE (R j).toLE) → i = j) := by
  let r (k : Fin 5) (a b : Fin 3) : Prop := a = b ∨
    (k = 1 ∧ a.val = 0 ∧ b.val = 1) ∨
    (k = 2 ∧ a.val = 0 ∧ (b.val = 1 ∨ b.val = 2)) ∨
    (k = 3 ∧ (a.val = 0 ∨ a.val = 1) ∧ b.val = 2) ∨
    (k = 4 ∧ a.val ≤ b.val)
  letI (k : Fin 5) (a b : Fin 3) : Decidable (r k a b) := by
    dsimp [r]
    infer_instance
  let R (k : Fin 5) : PartialOrder (Fin 3) := {
    le := r k
    lt := fun a b => r k a b ∧ ¬ r k b a
    lt_iff_le_not_ge := fun _ _ => Iff.rfl
    le_refl := fun _ => Or.inl rfl
    le_trans := by fin_cases k <;> decide
    le_antisymm := by fin_cases k <;> decide }
  have exhaustive : ∀ f : Fin 3 → Fin 3 → Bool,
      (∀ a, f a a = true) →
      (∀ a b c, f a b = true → f b c = true → f a c = true) →
      (∀ a b, f a b = true → f b a = true → a = b) →
      ∃ (i : Fin 5) (e : Equiv.Perm (Fin 3)),
        ∀ a b, f a b = true ↔ r i (e a) (e b) := by decide
  have distinct : ∀ (i j : Fin 5) (e : Equiv.Perm (Fin 3)),
      (∀ a b, r i a b ↔ r j (e a) (e b)) → i = j := by decide
  refine ⟨R, ?_, ?_⟩
  · intro P
    classical
    obtain ⟨i, e, he⟩ := exhaustive (fun a b => decide (P.le a b))
      (by intro a; exact decide_eq_true (P.le_refl a))
      (by intro a b c hab hbc; exact decide_eq_true (P.le_trans a b c
        (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (by
        intro a b hab hba
        exact P.le_antisymm a b (of_decide_eq_true hab) (of_decide_eq_true hba))
    refine ⟨i, ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩⟩
    intro a b
    exact (he a b).symm.trans decide_eq_true_iff
  · intro i j ⟨e⟩
    exact distinct i j e.toEquiv (fun a b => e.map_rel_iff.symm)
abbrev ThreeElementPartialOrders := @threeElementPartialOrders

end Kaplansky.SetTheoryAndMetricSpaces.Section1_3
