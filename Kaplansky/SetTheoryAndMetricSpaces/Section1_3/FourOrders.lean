import Kaplansky.SetTheoryAndMetricSpaces.Section1_3.Orders
import Mathlib.Tactic.FinCases

/-! Exercise 7: sixteen four-point orders, exactly two of which are lattices.
The finite tables and witnesses below are checked by Lean's kernel. -/
set_option autoImplicit false
namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem exercise_7 :
    ∃ Q : Fin 16 → PartialOrder (Fin 4),
      (∀ P : PartialOrder (Fin 4), ∃ k,
        Nonempty (@OrderIso (Fin 4) (Fin 4) P.toLE (Q k).toLE)) ∧
      (∀ i j, Nonempty (@OrderIso (Fin 4) (Fin 4) (Q i).toLE (Q j).toLE) → i = j) ∧
      (∀ k, ((∀ a b, ∃ u, @IsLUB (Fin 4) (Q k).toLE {a, b} u) ∧
        (∀ a b, ∃ l, @IsGLB (Fin 4) (Q k).toLE {a, b} l)) ↔ k = 13 ∨ k = 15) := by
  let T := Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool
  let rel (t : T) (i j : Fin 4) : Prop := (match i.val, j.val with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => true
    | 0, 1 => t.1
    | 0, 2 => t.2.1
    | 0, 3 => t.2.2.1
    | 1, 0 => t.2.2.2.1
    | 1, 2 => t.2.2.2.2.1
    | 1, 3 => t.2.2.2.2.2.1
    | 2, 0 => t.2.2.2.2.2.2.1
    | 2, 1 => t.2.2.2.2.2.2.2.1
    | 2, 3 => t.2.2.2.2.2.2.2.2.1
    | 3, 0 => t.2.2.2.2.2.2.2.2.2.1
    | 3, 1 => t.2.2.2.2.2.2.2.2.2.2.1
    | 3, 2 => t.2.2.2.2.2.2.2.2.2.2.2
    | _, _ => false) = true
  letI (t : T) (i j : Fin 4) : Decidable (rel t i j) :=
    inferInstanceAs (Decidable (_ = true))
  let valid (t : T) : Prop :=
    (∀ i, rel t i i) ∧ (∀ i j, rel t i j → rel t j i → i = j) ∧
      (∀ i j k, rel t i j → rel t j k → rel t i k)
  letI (t : T) : Decidable (valid t) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  let table (k : Fin 16) : T := match k.val with
    | 0 => (false, false, false, false, false, false, false, false, false, false, false, false)
    | 1 => (true, false, false, false, false, false, false, false, false, false, false, false)
    | 2 => (true, true, false, false, false, false, false, false, false, false, false, false)
    | 3 => (true, true, true, false, false, false, false, false, false, false, false, false)
    | 4 => (false, true, false, false, true, false, false, false, false, false, false, false)
    | 5 => (true, true, false, false, true, false, false, false, false, false, false, false)
    | 6 => (false, false, true, false, true, false, false, false, false, false, false, false)
    | 7 => (false, true, true, false, true, false, false, false, false, false, false, false)
    | 8 => (true, true, true, false, true, false, false, false, false, false, false, false)
    | 9 => (false, true, true, false, true, true, false, false, false, false, false, false)
    | 10 => (true, true, true, false, true, true, false, false, false, false, false, false)
    | 11 => (false, false, true, false, false, true, false, false, true, false, false, false)
    | 12 => (true, false, true, false, false, true, false, false, true, false, false, false)
    | 13 => (true, true, true, false, false, true, false, false, true, false, false, false)
    | 14 => (false, true, true, false, true, true, false, false, true, false, false, false)
    | _ => (true, true, true, false, true, true, false, false, true, false, false, false)
  let perm (x y z w : Fin 4) (i : Fin 4) : Fin 4 := match i.val with
    | 0 => x
    | 1 => y
    | 2 => z
    | _ => w
  have hv : ∀ k, valid (table k) := by decide
  let Q (k : Fin 16) : PartialOrder (Fin 4) := {
    le := rel (table k)
    lt := fun a b => rel (table k) a b ∧ ¬ rel (table k) b a
    lt_iff_le_not_ge := fun _ _ => Iff.rfl
    le_refl := (hv k).1
    le_antisymm := (hv k).2.1
    le_trans := (hv k).2.2 }
  let witness (t : T) : Fin 16 × Fin 4 × Fin 4 × Fin 4 × Fin 4 := match t with
    | (false, false, false, false, false, false, false, false, false, false, false, false) => (0, 0, 1, 2, 3)
    | (true, false, false, false, false, false, false, false, false, false, false, false) => (1, 0, 1, 2, 3)
    | (false, true, false, false, false, false, false, false, false, false, false, false) => (1, 0, 2, 1, 3)
    | (true, true, false, false, false, false, false, false, false, false, false, false) => (2, 0, 1, 2, 3)
    | (false, false, true, false, false, false, false, false, false, false, false, false) => (1, 0, 3, 1, 2)
    | (true, false, true, false, false, false, false, false, false, false, false, false) => (2, 0, 1, 3, 2)
    | (false, true, true, false, false, false, false, false, false, false, false, false) => (2, 0, 2, 3, 1)
    | (true, true, true, false, false, false, false, false, false, false, false, false) => (3, 0, 1, 2, 3)
    | (false, false, false, true, false, false, false, false, false, false, false, false) => (1, 1, 0, 2, 3)
    | (false, false, false, false, true, false, false, false, false, false, false, false) => (1, 1, 2, 0, 3)
    | (false, true, false, false, true, false, false, false, false, false, false, false) => (4, 0, 1, 2, 3)
    | (true, true, false, false, true, false, false, false, false, false, false, false) => (5, 0, 1, 2, 3)
    | (false, false, true, false, true, false, false, false, false, false, false, false) => (6, 0, 1, 2, 3)
    | (false, true, true, false, true, false, false, false, false, false, false, false) => (7, 0, 1, 2, 3)
    | (true, true, true, false, true, false, false, false, false, false, false, false) => (8, 0, 1, 2, 3)
    | (false, false, false, true, true, false, false, false, false, false, false, false) => (2, 1, 0, 2, 3)
    | (false, true, false, true, true, false, false, false, false, false, false, false) => (5, 1, 0, 2, 3)
    | (false, false, false, false, false, true, false, false, false, false, false, false) => (1, 1, 3, 0, 2)
    | (false, true, false, false, false, true, false, false, false, false, false, false) => (6, 0, 1, 3, 2)
    | (false, false, true, false, false, true, false, false, false, false, false, false) => (4, 0, 1, 3, 2)
    | (true, false, true, false, false, true, false, false, false, false, false, false) => (5, 0, 1, 3, 2)
    | (false, true, true, false, false, true, false, false, false, false, false, false) => (7, 0, 1, 3, 2)
    | (true, true, true, false, false, true, false, false, false, false, false, false) => (8, 0, 1, 3, 2)
    | (false, false, false, true, false, true, false, false, false, false, false, false) => (2, 1, 0, 3, 2)
    | (false, false, true, true, false, true, false, false, false, false, false, false) => (5, 1, 0, 3, 2)
    | (false, false, false, false, true, true, false, false, false, false, false, false) => (2, 1, 2, 3, 0)
    | (false, true, false, false, true, true, false, false, false, false, false, false) => (7, 1, 0, 2, 3)
    | (false, false, true, false, true, true, false, false, false, false, false, false) => (7, 1, 0, 3, 2)
    | (false, true, true, false, true, true, false, false, false, false, false, false) => (9, 0, 1, 2, 3)
    | (true, true, true, false, true, true, false, false, false, false, false, false) => (10, 0, 1, 2, 3)
    | (false, false, false, true, true, true, false, false, false, false, false, false) => (3, 1, 0, 2, 3)
    | (false, true, false, true, true, true, false, false, false, false, false, false) => (8, 1, 0, 2, 3)
    | (false, false, true, true, true, true, false, false, false, false, false, false) => (8, 1, 0, 3, 2)
    | (false, true, true, true, true, true, false, false, false, false, false, false) => (10, 1, 0, 2, 3)
    | (false, false, false, false, false, false, true, false, false, false, false, false) => (1, 2, 0, 1, 3)
    | (false, false, false, true, false, false, true, false, false, false, false, false) => (4, 1, 2, 0, 3)
    | (false, false, false, true, true, false, true, false, false, false, false, false) => (5, 1, 2, 0, 3)
    | (false, false, false, false, false, true, true, false, false, false, false, false) => (6, 1, 2, 0, 3)
    | (false, false, false, true, false, true, true, false, false, false, false, false) => (7, 1, 2, 0, 3)
    | (false, false, false, true, true, true, true, false, false, false, false, false) => (8, 1, 2, 0, 3)
    | (false, false, false, false, false, false, false, true, false, false, false, false) => (1, 2, 1, 0, 3)
    | (true, false, false, false, false, false, false, true, false, false, false, false) => (4, 0, 2, 1, 3)
    | (true, true, false, false, false, false, false, true, false, false, false, false) => (5, 0, 2, 1, 3)
    | (false, false, true, false, false, false, false, true, false, false, false, false) => (6, 0, 2, 1, 3)
    | (true, false, true, false, false, false, false, true, false, false, false, false) => (7, 0, 2, 1, 3)
    | (true, true, true, false, false, false, false, true, false, false, false, false) => (8, 0, 2, 1, 3)
    | (false, false, false, false, false, false, true, true, false, false, false, false) => (2, 2, 0, 1, 3)
    | (true, false, false, false, false, false, true, true, false, false, false, false) => (5, 2, 0, 1, 3)
    | (false, false, false, true, false, false, true, true, false, false, false, false) => (5, 2, 1, 0, 3)
    | (false, false, false, false, false, false, false, false, true, false, false, false) => (1, 2, 3, 0, 1)
    | (true, false, false, false, false, false, false, false, true, false, false, false) => (6, 0, 2, 3, 1)
    | (false, false, true, false, false, false, false, false, true, false, false, false) => (4, 0, 2, 3, 1)
    | (true, false, true, false, false, false, false, false, true, false, false, false) => (7, 0, 2, 3, 1)
    | (false, true, true, false, false, false, false, false, true, false, false, false) => (5, 0, 2, 3, 1)
    | (true, true, true, false, false, false, false, false, true, false, false, false) => (8, 0, 2, 3, 1)
    | (false, false, false, true, false, false, false, false, true, false, false, false) => (6, 1, 2, 3, 0)
    | (false, false, false, false, false, true, false, false, true, false, false, false) => (4, 1, 2, 3, 0)
    | (false, false, true, false, false, true, false, false, true, false, false, false) => (11, 0, 1, 2, 3)
    | (true, false, true, false, false, true, false, false, true, false, false, false) => (12, 0, 1, 2, 3)
    | (false, true, true, false, false, true, false, false, true, false, false, false) => (12, 0, 2, 1, 3)
    | (true, true, true, false, false, true, false, false, true, false, false, false) => (13, 0, 1, 2, 3)
    | (false, false, false, true, false, true, false, false, true, false, false, false) => (7, 1, 2, 3, 0)
    | (false, false, true, true, false, true, false, false, true, false, false, false) => (12, 1, 0, 2, 3)
    | (false, false, false, false, true, true, false, false, true, false, false, false) => (5, 1, 2, 3, 0)
    | (false, false, true, false, true, true, false, false, true, false, false, false) => (12, 1, 2, 0, 3)
    | (false, true, true, false, true, true, false, false, true, false, false, false) => (14, 0, 1, 2, 3)
    | (true, true, true, false, true, true, false, false, true, false, false, false) => (15, 0, 1, 2, 3)
    | (false, false, false, true, true, true, false, false, true, false, false, false) => (8, 1, 2, 3, 0)
    | (false, false, true, true, true, true, false, false, true, false, false, false) => (13, 1, 0, 2, 3)
    | (false, true, true, true, true, true, false, false, true, false, false, false) => (15, 1, 0, 2, 3)
    | (false, false, false, false, false, false, true, false, true, false, false, false) => (2, 2, 0, 3, 1)
    | (false, false, true, false, false, false, true, false, true, false, false, false) => (5, 2, 0, 3, 1)
    | (false, false, false, true, false, false, true, false, true, false, false, false) => (7, 2, 1, 0, 3)
    | (false, false, false, false, false, true, true, false, true, false, false, false) => (7, 2, 1, 3, 0)
    | (false, false, true, false, false, true, true, false, true, false, false, false) => (12, 2, 0, 1, 3)
    | (false, false, false, true, false, true, true, false, true, false, false, false) => (9, 1, 2, 0, 3)
    | (false, false, true, true, false, true, true, false, true, false, false, false) => (14, 1, 2, 0, 3)
    | (false, false, false, true, true, true, true, false, true, false, false, false) => (10, 1, 2, 0, 3)
    | (false, false, true, true, true, true, true, false, true, false, false, false) => (15, 1, 2, 0, 3)
    | (false, false, false, false, false, false, false, true, true, false, false, false) => (2, 2, 1, 3, 0)
    | (true, false, false, false, false, false, false, true, true, false, false, false) => (7, 2, 0, 1, 3)
    | (false, false, true, false, false, false, false, true, true, false, false, false) => (7, 2, 0, 3, 1)
    | (true, false, true, false, false, false, false, true, true, false, false, false) => (9, 0, 2, 1, 3)
    | (true, true, true, false, false, false, false, true, true, false, false, false) => (10, 0, 2, 1, 3)
    | (false, false, false, false, false, true, false, true, true, false, false, false) => (5, 2, 1, 3, 0)
    | (false, false, true, false, false, true, false, true, true, false, false, false) => (12, 2, 1, 0, 3)
    | (true, false, true, false, false, true, false, true, true, false, false, false) => (14, 0, 2, 1, 3)
    | (true, true, true, false, false, true, false, true, true, false, false, false) => (15, 0, 2, 1, 3)
    | (false, false, false, false, false, false, true, true, true, false, false, false) => (3, 2, 0, 1, 3)
    | (true, false, false, false, false, false, true, true, true, false, false, false) => (8, 2, 0, 1, 3)
    | (false, false, true, false, false, false, true, true, true, false, false, false) => (8, 2, 0, 3, 1)
    | (true, false, true, false, false, false, true, true, true, false, false, false) => (10, 2, 0, 1, 3)
    | (false, false, false, true, false, false, true, true, true, false, false, false) => (8, 2, 1, 0, 3)
    | (false, false, false, false, false, true, true, true, true, false, false, false) => (8, 2, 1, 3, 0)
    | (false, false, true, false, false, true, true, true, true, false, false, false) => (13, 2, 0, 1, 3)
    | (true, false, true, false, false, true, true, true, true, false, false, false) => (15, 2, 0, 1, 3)
    | (false, false, false, true, false, true, true, true, true, false, false, false) => (10, 2, 1, 0, 3)
    | (false, false, true, true, false, true, true, true, true, false, false, false) => (15, 2, 1, 0, 3)
    | (false, false, false, false, false, false, false, false, false, true, false, false) => (1, 3, 0, 1, 2)
    | (false, false, false, true, false, false, false, false, false, true, false, false) => (4, 1, 3, 0, 2)
    | (false, false, false, false, true, false, false, false, false, true, false, false) => (6, 1, 3, 0, 2)
    | (false, false, false, true, true, false, false, false, false, true, false, false) => (7, 1, 3, 0, 2)
    | (false, false, false, true, false, true, false, false, false, true, false, false) => (5, 1, 3, 0, 2)
    | (false, false, false, true, true, true, false, false, false, true, false, false) => (8, 1, 3, 0, 2)
    | (false, false, false, false, false, false, true, false, false, true, false, false) => (4, 2, 3, 0, 1)
    | (false, false, false, true, false, false, true, false, false, true, false, false) => (11, 1, 2, 3, 0)
    | (false, false, false, true, true, false, true, false, false, true, false, false) => (12, 1, 2, 3, 0)
    | (false, false, false, true, false, true, true, false, false, true, false, false) => (12, 1, 3, 2, 0)
    | (false, false, false, true, true, true, true, false, false, true, false, false) => (13, 1, 2, 3, 0)
    | (false, false, false, false, false, false, false, true, false, true, false, false) => (6, 2, 3, 0, 1)
    | (false, false, false, false, false, false, true, true, false, true, false, false) => (7, 2, 3, 0, 1)
    | (false, false, false, true, false, false, true, true, false, true, false, false) => (12, 2, 1, 3, 0)
    | (false, false, false, false, false, false, true, false, true, true, false, false) => (5, 2, 3, 0, 1)
    | (false, false, false, true, false, false, true, false, true, true, false, false) => (12, 2, 3, 1, 0)
    | (false, false, false, true, false, true, true, false, true, true, false, false) => (14, 1, 2, 3, 0)
    | (false, false, false, true, true, true, true, false, true, true, false, false) => (15, 1, 2, 3, 0)
    | (false, false, false, false, false, false, true, true, true, true, false, false) => (8, 2, 3, 0, 1)
    | (false, false, false, true, false, false, true, true, true, true, false, false) => (13, 2, 1, 3, 0)
    | (false, false, false, true, false, true, true, true, true, true, false, false) => (15, 2, 1, 3, 0)
    | (false, false, false, false, false, false, false, false, false, false, true, false) => (1, 3, 1, 0, 2)
    | (true, false, false, false, false, false, false, false, false, false, true, false) => (4, 0, 3, 1, 2)
    | (false, true, false, false, false, false, false, false, false, false, true, false) => (6, 0, 3, 1, 2)
    | (true, true, false, false, false, false, false, false, false, false, true, false) => (7, 0, 3, 1, 2)
    | (true, false, true, false, false, false, false, false, false, false, true, false) => (5, 0, 3, 1, 2)
    | (true, true, true, false, false, false, false, false, false, false, true, false) => (8, 0, 3, 1, 2)
    | (false, false, false, false, false, false, true, false, false, false, true, false) => (6, 2, 3, 1, 0)
    | (false, false, false, false, false, false, false, true, false, false, true, false) => (4, 2, 3, 1, 0)
    | (true, false, false, false, false, false, false, true, false, false, true, false) => (11, 0, 2, 3, 1)
    | (true, true, false, false, false, false, false, true, false, false, true, false) => (12, 0, 2, 3, 1)
    | (true, false, true, false, false, false, false, true, false, false, true, false) => (12, 0, 3, 2, 1)
    | (true, true, true, false, false, false, false, true, false, false, true, false) => (13, 0, 2, 3, 1)
    | (false, false, false, false, false, false, true, true, false, false, true, false) => (7, 2, 3, 1, 0)
    | (true, false, false, false, false, false, true, true, false, false, true, false) => (12, 2, 0, 3, 1)
    | (false, false, false, false, false, false, false, true, true, false, true, false) => (5, 2, 3, 1, 0)
    | (true, false, false, false, false, false, false, true, true, false, true, false) => (12, 2, 3, 0, 1)
    | (true, false, true, false, false, false, false, true, true, false, true, false) => (14, 0, 2, 3, 1)
    | (true, true, true, false, false, false, false, true, true, false, true, false) => (15, 0, 2, 3, 1)
    | (false, false, false, false, false, false, true, true, true, false, true, false) => (8, 2, 3, 1, 0)
    | (true, false, false, false, false, false, true, true, true, false, true, false) => (13, 2, 0, 3, 1)
    | (true, false, true, false, false, false, true, true, true, false, true, false) => (15, 2, 0, 3, 1)
    | (false, false, false, false, false, false, false, false, false, true, true, false) => (2, 3, 0, 1, 2)
    | (true, false, false, false, false, false, false, false, false, true, true, false) => (5, 3, 0, 1, 2)
    | (false, false, false, true, false, false, false, false, false, true, true, false) => (5, 3, 1, 0, 2)
    | (false, false, false, false, false, false, true, false, false, true, true, false) => (7, 3, 2, 0, 1)
    | (false, false, false, true, false, false, true, false, false, true, true, false) => (12, 3, 1, 2, 0)
    | (false, false, false, false, false, false, false, true, false, true, true, false) => (7, 3, 2, 1, 0)
    | (true, false, false, false, false, false, false, true, false, true, true, false) => (12, 3, 0, 2, 1)
    | (false, false, false, false, false, false, true, true, false, true, true, false) => (9, 2, 3, 0, 1)
    | (true, false, false, false, false, false, true, true, false, true, true, false) => (14, 2, 3, 0, 1)
    | (false, false, false, true, false, false, true, true, false, true, true, false) => (14, 2, 3, 1, 0)
    | (false, false, false, false, false, false, true, true, true, true, true, false) => (10, 2, 3, 0, 1)
    | (true, false, false, false, false, false, true, true, true, true, true, false) => (15, 2, 3, 0, 1)
    | (false, false, false, true, false, false, true, true, true, true, true, false) => (15, 2, 3, 1, 0)
    | (false, false, false, false, false, false, false, false, false, false, false, true) => (1, 3, 2, 0, 1)
    | (true, false, false, false, false, false, false, false, false, false, false, true) => (6, 0, 3, 2, 1)
    | (false, true, false, false, false, false, false, false, false, false, false, true) => (4, 0, 3, 2, 1)
    | (true, true, false, false, false, false, false, false, false, false, false, true) => (7, 0, 3, 2, 1)
    | (false, true, true, false, false, false, false, false, false, false, false, true) => (5, 0, 3, 2, 1)
    | (true, true, true, false, false, false, false, false, false, false, false, true) => (8, 0, 3, 2, 1)
    | (false, false, false, true, false, false, false, false, false, false, false, true) => (6, 1, 3, 2, 0)
    | (false, false, false, false, true, false, false, false, false, false, false, true) => (4, 1, 3, 2, 0)
    | (false, true, false, false, true, false, false, false, false, false, false, true) => (11, 0, 1, 3, 2)
    | (true, true, false, false, true, false, false, false, false, false, false, true) => (12, 0, 1, 3, 2)
    | (false, true, true, false, true, false, false, false, false, false, false, true) => (12, 0, 3, 1, 2)
    | (true, true, true, false, true, false, false, false, false, false, false, true) => (13, 0, 1, 3, 2)
    | (false, false, false, true, true, false, false, false, false, false, false, true) => (7, 1, 3, 2, 0)
    | (false, true, false, true, true, false, false, false, false, false, false, true) => (12, 1, 0, 3, 2)
    | (false, false, false, false, true, true, false, false, false, false, false, true) => (5, 1, 3, 2, 0)
    | (false, true, false, false, true, true, false, false, false, false, false, true) => (12, 1, 3, 0, 2)
    | (false, true, true, false, true, true, false, false, false, false, false, true) => (14, 0, 1, 3, 2)
    | (true, true, true, false, true, true, false, false, false, false, false, true) => (15, 0, 1, 3, 2)
    | (false, false, false, true, true, true, false, false, false, false, false, true) => (8, 1, 3, 2, 0)
    | (false, true, false, true, true, true, false, false, false, false, false, true) => (13, 1, 0, 3, 2)
    | (false, true, true, true, true, true, false, false, false, false, false, true) => (15, 1, 0, 3, 2)
    | (false, false, false, false, false, false, false, false, false, true, false, true) => (2, 3, 0, 2, 1)
    | (false, true, false, false, false, false, false, false, false, true, false, true) => (5, 3, 0, 2, 1)
    | (false, false, false, true, false, false, false, false, false, true, false, true) => (7, 3, 1, 0, 2)
    | (false, false, false, false, true, false, false, false, false, true, false, true) => (7, 3, 1, 2, 0)
    | (false, true, false, false, true, false, false, false, false, true, false, true) => (12, 3, 0, 1, 2)
    | (false, false, false, true, true, false, false, false, false, true, false, true) => (9, 1, 3, 0, 2)
    | (false, true, false, true, true, false, false, false, false, true, false, true) => (14, 1, 3, 0, 2)
    | (false, false, false, true, true, true, false, false, false, true, false, true) => (10, 1, 3, 0, 2)
    | (false, true, false, true, true, true, false, false, false, true, false, true) => (15, 1, 3, 0, 2)
    | (false, false, false, false, false, false, true, false, false, true, false, true) => (5, 3, 2, 0, 1)
    | (false, false, false, true, false, false, true, false, false, true, false, true) => (12, 3, 2, 1, 0)
    | (false, false, false, true, true, false, true, false, false, true, false, true) => (14, 1, 3, 2, 0)
    | (false, false, false, true, true, true, true, false, false, true, false, true) => (15, 1, 3, 2, 0)
    | (false, false, false, false, false, false, false, false, false, false, true, true) => (2, 3, 1, 2, 0)
    | (true, false, false, false, false, false, false, false, false, false, true, true) => (7, 3, 0, 1, 2)
    | (false, true, false, false, false, false, false, false, false, false, true, true) => (7, 3, 0, 2, 1)
    | (true, true, false, false, false, false, false, false, false, false, true, true) => (9, 0, 3, 1, 2)
    | (true, true, true, false, false, false, false, false, false, false, true, true) => (10, 0, 3, 1, 2)
    | (false, false, false, false, true, false, false, false, false, false, true, true) => (5, 3, 1, 2, 0)
    | (false, true, false, false, true, false, false, false, false, false, true, true) => (12, 3, 1, 0, 2)
    | (true, true, false, false, true, false, false, false, false, false, true, true) => (14, 0, 3, 1, 2)
    | (true, true, true, false, true, false, false, false, false, false, true, true) => (15, 0, 3, 1, 2)
    | (false, false, false, false, false, false, false, true, false, false, true, true) => (5, 3, 2, 1, 0)
    | (true, false, false, false, false, false, false, true, false, false, true, true) => (12, 3, 2, 0, 1)
    | (true, true, false, false, false, false, false, true, false, false, true, true) => (14, 0, 3, 2, 1)
    | (true, true, true, false, false, false, false, true, false, false, true, true) => (15, 0, 3, 2, 1)
    | (false, false, false, false, false, false, false, false, false, true, true, true) => (3, 3, 0, 1, 2)
    | (true, false, false, false, false, false, false, false, false, true, true, true) => (8, 3, 0, 1, 2)
    | (false, true, false, false, false, false, false, false, false, true, true, true) => (8, 3, 0, 2, 1)
    | (true, true, false, false, false, false, false, false, false, true, true, true) => (10, 3, 0, 1, 2)
    | (false, false, false, true, false, false, false, false, false, true, true, true) => (8, 3, 1, 0, 2)
    | (false, false, false, false, true, false, false, false, false, true, true, true) => (8, 3, 1, 2, 0)
    | (false, true, false, false, true, false, false, false, false, true, true, true) => (13, 3, 0, 1, 2)
    | (true, true, false, false, true, false, false, false, false, true, true, true) => (15, 3, 0, 1, 2)
    | (false, false, false, true, true, false, false, false, false, true, true, true) => (10, 3, 1, 0, 2)
    | (false, true, false, true, true, false, false, false, false, true, true, true) => (15, 3, 1, 0, 2)
    | (false, false, false, false, false, false, true, false, false, true, true, true) => (8, 3, 2, 0, 1)
    | (false, false, false, true, false, false, true, false, false, true, true, true) => (13, 3, 1, 2, 0)
    | (false, false, false, true, true, false, true, false, false, true, true, true) => (15, 3, 1, 2, 0)
    | (false, false, false, false, false, false, false, true, false, true, true, true) => (8, 3, 2, 1, 0)
    | (true, false, false, false, false, false, false, true, false, true, true, true) => (13, 3, 0, 2, 1)
    | (true, true, false, false, false, false, false, true, false, true, true, true) => (15, 3, 0, 2, 1)
    | (false, false, false, false, false, false, true, true, false, true, true, true) => (10, 3, 2, 0, 1)
    | (true, false, false, false, false, false, true, true, false, true, true, true) => (15, 3, 2, 0, 1)
    | (false, false, false, true, false, false, true, true, false, true, true, true) => (15, 3, 2, 1, 0)
    | _ => (0, 0, 1, 2, 3)
  have certificate : ∀ t : T,
      let w := witness t
      let f := perm w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2
      valid t → Function.Bijective f ∧
        (∀ i j, rel t (f i) (f j) ↔ rel (table w.1) i j) := by decide
  have distinct : ∀ i j : Fin 16, ∀ x y z w : Fin 4,
      Function.Injective (perm x y z w) →
      (∀ a b, rel (table j) (perm x y z w a) (perm x y z w b) ↔ rel (table i) a b) →
      i = j := by decide
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro P
    classical
    let t : T := (decide (P.le 0 1), decide (P.le 0 2), decide (P.le 0 3), decide (P.le 1 0), decide (P.le 1 2), decide (P.le 1 3), decide (P.le 2 0), decide (P.le 2 1), decide (P.le 2 3), decide (P.le 3 0), decide (P.le 3 1), decide (P.le 3 2))
    have ht : ∀ a b, rel t a b ↔ P.le a b := by
      intro a b
      fin_cases a <;> fin_cases b <;>
        first | exact decide_eq_true_iff | exact iff_of_true rfl (P.le_refl _)
    have hvalid : valid t := ⟨fun a => (ht a a).mpr (P.le_refl a),
      fun a b hab hba => P.le_antisymm a b ((ht a b).mp hab) ((ht b a).mp hba),
      fun a b c hab hbc => (ht a c).mpr (P.le_trans a b c ((ht a b).mp hab) ((ht b c).mp hbc))⟩
    let w := witness t
    let f := perm w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2
    have hc := certificate t hvalid
    let e : @OrderIso (Fin 4) (Fin 4) (Q w.1).toLE P.toLE := {
      toEquiv := Equiv.ofBijective f hc.1
      map_rel_iff' := fun {a b} => (ht (f a) (f b)).symm.trans (hc.2 a b) }
    exact ⟨w.1, ⟨@OrderIso.symm (Fin 4) (Fin 4) (Q w.1).toLE P.toLE e⟩⟩
  · intro i j ⟨e⟩
    have he : perm (e 0) (e 1) (e 2) (e 3) = e := by
      funext a
      fin_cases a <;> rfl
    apply distinct i j (e 0) (e 1) (e 2) (e 3)
    · rw [he]; exact e.toEquiv.injective
    · rw [he]; exact fun _ _ => e.map_rel_iff
  · simp only [IsLUB, IsGLB, IsLeast, IsGreatest, upperBounds, lowerBounds, Set.mem_setOf_eq,
      Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
    change ∀ k, ((∀ a b, ∃ u, (rel (table k) a u ∧ rel (table k) b u) ∧
      ∀ v, (rel (table k) a v ∧ rel (table k) b v) → rel (table k) u v) ∧
      (∀ a b, ∃ l, (rel (table k) l a ∧ rel (table k) l b) ∧
      ∀ v, (rel (table k) v a ∧ rel (table k) v b) → rel (table k) v l)) ↔ k = 13 ∨ k = 15
    decide
abbrev FourElementPosetClassification := @exercise_7

end Kaplansky.SetTheoryAndMetricSpaces.Section1_3
