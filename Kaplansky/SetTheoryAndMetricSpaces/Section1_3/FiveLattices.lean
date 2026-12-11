import Kaplansky.SetTheoryAndMetricSpaces.Section1_3.Orders
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.FinCases

/-! Exercise 8: five lattices on five points, two nondistributive.
The operation tables and classification certificates are kernel checked. -/
set_option autoImplicit false
namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem exercise_8 :
    ∃ Q : Fin 5 → Lattice (Fin 5),
      (∀ L : Lattice (Fin 5), ∃ k,
        Nonempty (@OrderIso (Fin 5) (Fin 5) L.toLE (Q k).toLE)) ∧
      (∀ i j, Nonempty (@OrderIso (Fin 5) (Fin 5) (Q i).toLE (Q j).toLE) → i = j) ∧
      (∀ k, (∀ a b c, (Q k).inf a ((Q k).sup b c) =
        (Q k).sup ((Q k).inf a b) ((Q k).inf a c)) ↔ k ≠ 0 ∧ k ≠ 1) := by
  let T := Bool × Bool × Bool × Bool × Bool × Bool
  let rel (t : T) (i j : Fin 5) : Prop := (match i.val, j.val with
    | 0, _ | _, 4 | 1, 1 | 2, 2 | 3, 3 => true
    | 1, 2 => t.1
    | 1, 3 => t.2.1
    | 2, 1 => t.2.2.1
    | 2, 3 => t.2.2.2.1
    | 3, 1 => t.2.2.2.2.1
    | 3, 2 => t.2.2.2.2.2
    | _, _ => false) = true
  letI (t : T) (i j : Fin 5) : Decidable (rel t i j) :=
    inferInstanceAs (Decidable (_ = true))
  let valid (t : T) : Prop := (∀ i, rel t i i) ∧
    (∀ i j, rel t i j → rel t j i → i = j) ∧
    (∀ i j k, rel t i j → rel t j k → rel t i k)
  letI (t : T) : Decidable (valid t) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  let table (k : Fin 5) : T := match k.val with
    | 0 => (false, false, false, false, false, false)
    | 1 => (true, false, false, false, false, false)
    | 2 => (true, true, false, false, false, false)
    | 3 => (false, true, false, true, false, false)
    | _ => (true, true, false, true, false, false)
  let perm (a b c d e : Fin 5) (i : Fin 5) : Fin 5 := match i.val with
    | 0 => a
    | 1 => b
    | 2 => c
    | 3 => d
    | _ => e
  have hv : ∀ k, valid (table k) := by decide
  let sup (k a b : Fin 5) : Fin 5 := match k.val, a.val, b.val with
    | 0, 0, 0 => 0
    | 0, 0, 1 => 1
    | 0, 0, 2 => 2
    | 0, 0, 3 => 3
    | 0, 0, 4 => 4
    | 0, 1, 0 => 1
    | 0, 1, 1 => 1
    | 0, 1, 2 => 4
    | 0, 1, 3 => 4
    | 0, 1, 4 => 4
    | 0, 2, 0 => 2
    | 0, 2, 1 => 4
    | 0, 2, 2 => 2
    | 0, 2, 3 => 4
    | 0, 2, 4 => 4
    | 0, 3, 0 => 3
    | 0, 3, 1 => 4
    | 0, 3, 2 => 4
    | 0, 3, 3 => 3
    | 0, 3, 4 => 4
    | 0, 4, 0 => 4
    | 0, 4, 1 => 4
    | 0, 4, 2 => 4
    | 0, 4, 3 => 4
    | 0, 4, 4 => 4
    | 1, 0, 0 => 0
    | 1, 0, 1 => 1
    | 1, 0, 2 => 2
    | 1, 0, 3 => 3
    | 1, 0, 4 => 4
    | 1, 1, 0 => 1
    | 1, 1, 1 => 1
    | 1, 1, 2 => 2
    | 1, 1, 3 => 4
    | 1, 1, 4 => 4
    | 1, 2, 0 => 2
    | 1, 2, 1 => 2
    | 1, 2, 2 => 2
    | 1, 2, 3 => 4
    | 1, 2, 4 => 4
    | 1, 3, 0 => 3
    | 1, 3, 1 => 4
    | 1, 3, 2 => 4
    | 1, 3, 3 => 3
    | 1, 3, 4 => 4
    | 1, 4, 0 => 4
    | 1, 4, 1 => 4
    | 1, 4, 2 => 4
    | 1, 4, 3 => 4
    | 1, 4, 4 => 4
    | 2, 0, 0 => 0
    | 2, 0, 1 => 1
    | 2, 0, 2 => 2
    | 2, 0, 3 => 3
    | 2, 0, 4 => 4
    | 2, 1, 0 => 1
    | 2, 1, 1 => 1
    | 2, 1, 2 => 2
    | 2, 1, 3 => 3
    | 2, 1, 4 => 4
    | 2, 2, 0 => 2
    | 2, 2, 1 => 2
    | 2, 2, 2 => 2
    | 2, 2, 3 => 4
    | 2, 2, 4 => 4
    | 2, 3, 0 => 3
    | 2, 3, 1 => 3
    | 2, 3, 2 => 4
    | 2, 3, 3 => 3
    | 2, 3, 4 => 4
    | 2, 4, 0 => 4
    | 2, 4, 1 => 4
    | 2, 4, 2 => 4
    | 2, 4, 3 => 4
    | 2, 4, 4 => 4
    | 3, 0, 0 => 0
    | 3, 0, 1 => 1
    | 3, 0, 2 => 2
    | 3, 0, 3 => 3
    | 3, 0, 4 => 4
    | 3, 1, 0 => 1
    | 3, 1, 1 => 1
    | 3, 1, 2 => 3
    | 3, 1, 3 => 3
    | 3, 1, 4 => 4
    | 3, 2, 0 => 2
    | 3, 2, 1 => 3
    | 3, 2, 2 => 2
    | 3, 2, 3 => 3
    | 3, 2, 4 => 4
    | 3, 3, 0 => 3
    | 3, 3, 1 => 3
    | 3, 3, 2 => 3
    | 3, 3, 3 => 3
    | 3, 3, 4 => 4
    | 3, 4, 0 => 4
    | 3, 4, 1 => 4
    | 3, 4, 2 => 4
    | 3, 4, 3 => 4
    | 3, 4, 4 => 4
    | 4, 0, 0 => 0
    | 4, 0, 1 => 1
    | 4, 0, 2 => 2
    | 4, 0, 3 => 3
    | 4, 0, 4 => 4
    | 4, 1, 0 => 1
    | 4, 1, 1 => 1
    | 4, 1, 2 => 2
    | 4, 1, 3 => 3
    | 4, 1, 4 => 4
    | 4, 2, 0 => 2
    | 4, 2, 1 => 2
    | 4, 2, 2 => 2
    | 4, 2, 3 => 3
    | 4, 2, 4 => 4
    | 4, 3, 0 => 3
    | 4, 3, 1 => 3
    | 4, 3, 2 => 3
    | 4, 3, 3 => 3
    | 4, 3, 4 => 4
    | 4, 4, 0 => 4
    | 4, 4, 1 => 4
    | 4, 4, 2 => 4
    | 4, 4, 3 => 4
    | 4, 4, 4 => 4
    | _, _, _ => 0
  let inf (k a b : Fin 5) : Fin 5 := match k.val, a.val, b.val with
    | 0, 0, 0 => 0
    | 0, 0, 1 => 0
    | 0, 0, 2 => 0
    | 0, 0, 3 => 0
    | 0, 0, 4 => 0
    | 0, 1, 0 => 0
    | 0, 1, 1 => 1
    | 0, 1, 2 => 0
    | 0, 1, 3 => 0
    | 0, 1, 4 => 1
    | 0, 2, 0 => 0
    | 0, 2, 1 => 0
    | 0, 2, 2 => 2
    | 0, 2, 3 => 0
    | 0, 2, 4 => 2
    | 0, 3, 0 => 0
    | 0, 3, 1 => 0
    | 0, 3, 2 => 0
    | 0, 3, 3 => 3
    | 0, 3, 4 => 3
    | 0, 4, 0 => 0
    | 0, 4, 1 => 1
    | 0, 4, 2 => 2
    | 0, 4, 3 => 3
    | 0, 4, 4 => 4
    | 1, 0, 0 => 0
    | 1, 0, 1 => 0
    | 1, 0, 2 => 0
    | 1, 0, 3 => 0
    | 1, 0, 4 => 0
    | 1, 1, 0 => 0
    | 1, 1, 1 => 1
    | 1, 1, 2 => 1
    | 1, 1, 3 => 0
    | 1, 1, 4 => 1
    | 1, 2, 0 => 0
    | 1, 2, 1 => 1
    | 1, 2, 2 => 2
    | 1, 2, 3 => 0
    | 1, 2, 4 => 2
    | 1, 3, 0 => 0
    | 1, 3, 1 => 0
    | 1, 3, 2 => 0
    | 1, 3, 3 => 3
    | 1, 3, 4 => 3
    | 1, 4, 0 => 0
    | 1, 4, 1 => 1
    | 1, 4, 2 => 2
    | 1, 4, 3 => 3
    | 1, 4, 4 => 4
    | 2, 0, 0 => 0
    | 2, 0, 1 => 0
    | 2, 0, 2 => 0
    | 2, 0, 3 => 0
    | 2, 0, 4 => 0
    | 2, 1, 0 => 0
    | 2, 1, 1 => 1
    | 2, 1, 2 => 1
    | 2, 1, 3 => 1
    | 2, 1, 4 => 1
    | 2, 2, 0 => 0
    | 2, 2, 1 => 1
    | 2, 2, 2 => 2
    | 2, 2, 3 => 1
    | 2, 2, 4 => 2
    | 2, 3, 0 => 0
    | 2, 3, 1 => 1
    | 2, 3, 2 => 1
    | 2, 3, 3 => 3
    | 2, 3, 4 => 3
    | 2, 4, 0 => 0
    | 2, 4, 1 => 1
    | 2, 4, 2 => 2
    | 2, 4, 3 => 3
    | 2, 4, 4 => 4
    | 3, 0, 0 => 0
    | 3, 0, 1 => 0
    | 3, 0, 2 => 0
    | 3, 0, 3 => 0
    | 3, 0, 4 => 0
    | 3, 1, 0 => 0
    | 3, 1, 1 => 1
    | 3, 1, 2 => 0
    | 3, 1, 3 => 1
    | 3, 1, 4 => 1
    | 3, 2, 0 => 0
    | 3, 2, 1 => 0
    | 3, 2, 2 => 2
    | 3, 2, 3 => 2
    | 3, 2, 4 => 2
    | 3, 3, 0 => 0
    | 3, 3, 1 => 1
    | 3, 3, 2 => 2
    | 3, 3, 3 => 3
    | 3, 3, 4 => 3
    | 3, 4, 0 => 0
    | 3, 4, 1 => 1
    | 3, 4, 2 => 2
    | 3, 4, 3 => 3
    | 3, 4, 4 => 4
    | 4, 0, 0 => 0
    | 4, 0, 1 => 0
    | 4, 0, 2 => 0
    | 4, 0, 3 => 0
    | 4, 0, 4 => 0
    | 4, 1, 0 => 0
    | 4, 1, 1 => 1
    | 4, 1, 2 => 1
    | 4, 1, 3 => 1
    | 4, 1, 4 => 1
    | 4, 2, 0 => 0
    | 4, 2, 1 => 1
    | 4, 2, 2 => 2
    | 4, 2, 3 => 2
    | 4, 2, 4 => 2
    | 4, 3, 0 => 0
    | 4, 3, 1 => 1
    | 4, 3, 2 => 2
    | 4, 3, 3 => 3
    | 4, 3, 4 => 3
    | 4, 4, 0 => 0
    | 4, 4, 1 => 1
    | 4, 4, 2 => 2
    | 4, 4, 3 => 3
    | 4, 4, 4 => 4
    | _, _, _ => 0
  have laws : ∀ k,
      (∀ a b, rel (table k) a (sup k a b)) ∧
      (∀ a b, rel (table k) b (sup k a b)) ∧
      (∀ a b c, rel (table k) a c → rel (table k) b c → rel (table k) (sup k a b) c) ∧
      (∀ a b, rel (table k) (inf k a b) a) ∧
      (∀ a b, rel (table k) (inf k a b) b) ∧
      (∀ a b c, rel (table k) c a → rel (table k) c b → rel (table k) c (inf k a b)) := by decide
  let Q (k : Fin 5) : Lattice (Fin 5) := {
    le := rel (table k)
    lt := fun a b => rel (table k) a b ∧ ¬ rel (table k) b a
    lt_iff_le_not_ge := fun _ _ => Iff.rfl
    le_refl := (hv k).1
    le_antisymm := (hv k).2.1
    le_trans := (hv k).2.2
    sup := sup k
    inf := inf k
    le_sup_left := (laws k).1
    le_sup_right := (laws k).2.1
    sup_le := (laws k).2.2.1
    inf_le_left := (laws k).2.2.2.1
    inf_le_right := (laws k).2.2.2.2.1
    le_inf := fun a b c => (laws k).2.2.2.2.2 b c a }
  let witness (t : T) : Fin 5 × Fin 5 × Fin 5 × Fin 5 := match t with
    | (false, false, false, false, false, false) => (0, 1, 2, 3)
    | (true, false, false, false, false, false) => (1, 1, 2, 3)
    | (false, true, false, false, false, false) => (1, 1, 3, 2)
    | (true, true, false, false, false, false) => (2, 1, 2, 3)
    | (false, false, true, false, false, false) => (1, 2, 1, 3)
    | (false, false, false, true, false, false) => (1, 2, 3, 1)
    | (false, true, false, true, false, false) => (3, 1, 2, 3)
    | (true, true, false, true, false, false) => (4, 1, 2, 3)
    | (false, false, true, true, false, false) => (2, 2, 1, 3)
    | (false, true, true, true, false, false) => (4, 2, 1, 3)
    | (false, false, false, false, true, false) => (1, 3, 1, 2)
    | (false, false, true, false, true, false) => (3, 2, 3, 1)
    | (false, false, true, true, true, false) => (4, 2, 3, 1)
    | (false, false, false, false, false, true) => (1, 3, 2, 1)
    | (true, false, false, false, false, true) => (3, 1, 3, 2)
    | (true, true, false, false, false, true) => (4, 1, 3, 2)
    | (false, false, false, false, true, true) => (2, 3, 1, 2)
    | (true, false, false, false, true, true) => (4, 3, 1, 2)
    | (false, false, true, false, true, true) => (4, 3, 2, 1)
    | _ => (0, 1, 2, 3)
  have certificate : ∀ t : T, let w := witness t; let f := perm 0 w.2.1 w.2.2.1 w.2.2.2 4
      valid t → Function.Bijective f ∧ (∀ a b, rel t (f a) (f b) ↔ rel (table w.1) a b) := by decide
  have distinct : ∀ i j a b c d e,
      Function.Injective (perm a b c d e) →
      (∀ x y, rel (table j) (perm a b c d e x) (perm a b c d e y) ↔ rel (table i) x y) → i = j := by decide
  have enumerate : ∀ b t : Fin 5, b ≠ t → ∃ x y z,
      Function.Bijective (perm b x y z t) := by decide
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro L
    classical
    obtain ⟨⟨t, htBound⟩, b, hbBound⟩ :=
      @nonemptyFiniteSubsetHasBounds (Fin 5) L Set.univ Set.finite_univ ⟨0, Set.mem_univ _⟩
    have hne : b ≠ t := by
      intro h
      have heq (a : Fin 5) : a = b :=
        L.le_antisymm a b (h.symm ▸ htBound.1 (Set.mem_univ a)) (hbBound.1 (Set.mem_univ a))
      exact (by decide : (0 : Fin 5) ≠ 1) ((heq 0).trans (heq 1).symm)
    obtain ⟨x, y, z, he⟩ := enumerate b t hne
    let e : Equiv.Perm (Fin 5) := Equiv.ofBijective (perm b x y z t) he
    have hb (i) : L.le (e 0) (e i) := hbBound.1 (Set.mem_univ _)
    have ht (i) : L.le (e i) (e 4) := htBound.1 (Set.mem_univ _)
    have hlo (i) : L.le (e i) (e 0) → i = 0 := fun h => e.injective (L.le_antisymm _ _ h (hb i))
    have hup (i) : L.le (e 4) (e i) → i = 4 := fun h => e.injective (L.le_antisymm _ _ (ht i) h)
    let t : T := (decide (L.le (e 1) (e 2)), decide (L.le (e 1) (e 3)), decide (L.le (e 2) (e 1)), decide (L.le (e 2) (e 3)), decide (L.le (e 3) (e 1)), decide (L.le (e 3) (e 2)))
    have hrel : ∀ a b, rel t a b ↔ L.le (e a) (e b) := by
      intro a b
      fin_cases a <;> fin_cases b
      · exact iff_of_true rfl (hb 0)
      · exact iff_of_true rfl (hb 1)
      · exact iff_of_true rfl (hb 2)
      · exact iff_of_true rfl (hb 3)
      · exact iff_of_true rfl (hb 4)
      · exact iff_of_false Bool.false_ne_true (fun h => (by decide : (1 : Fin 5) ≠ 0) (hlo 1 h))
      · exact iff_of_true rfl (L.le_refl (e 1))
      · exact decide_eq_true_iff
      · exact decide_eq_true_iff
      · exact iff_of_true rfl (ht 1)
      · exact iff_of_false Bool.false_ne_true (fun h => (by decide : (2 : Fin 5) ≠ 0) (hlo 2 h))
      · exact decide_eq_true_iff
      · exact iff_of_true rfl (L.le_refl (e 2))
      · exact decide_eq_true_iff
      · exact iff_of_true rfl (ht 2)
      · exact iff_of_false Bool.false_ne_true (fun h => (by decide : (3 : Fin 5) ≠ 0) (hlo 3 h))
      · exact decide_eq_true_iff
      · exact decide_eq_true_iff
      · exact iff_of_true rfl (L.le_refl (e 3))
      · exact iff_of_true rfl (ht 3)
      · exact iff_of_false Bool.false_ne_true (fun h => (by decide : (4 : Fin 5) ≠ 0) (hlo 4 h))
      · exact iff_of_false Bool.false_ne_true (fun h => (by decide : (1 : Fin 5) ≠ 4) (hup 1 h))
      · exact iff_of_false Bool.false_ne_true (fun h => (by decide : (2 : Fin 5) ≠ 4) (hup 2 h))
      · exact iff_of_false Bool.false_ne_true (fun h => (by decide : (3 : Fin 5) ≠ 4) (hup 3 h))
      · exact iff_of_true rfl (ht 4)
    have hvalid : valid t := ⟨fun a => (hrel a a).mpr (L.le_refl _),
      fun a b hab hba => e.injective (L.le_antisymm _ _ ((hrel a b).mp hab) ((hrel b a).mp hba)),
      fun a b c hab hbc => (hrel a c).mpr (L.le_trans _ _ _ ((hrel a b).mp hab) ((hrel b c).mp hbc))⟩
    let w := witness t
    let f := perm 0 w.2.1 w.2.2.1 w.2.2.2 4
    have hc := certificate t hvalid
    let g : @OrderIso (Fin 5) (Fin 5) (Q w.1).toLE L.toLE := {
      toEquiv := (Equiv.ofBijective f hc.1).trans e
      map_rel_iff' := fun {a b} => (hrel (f a) (f b)).symm.trans (hc.2 a b) }
    exact ⟨w.1, ⟨@OrderIso.symm (Fin 5) (Fin 5) (Q w.1).toLE L.toLE g⟩⟩
  · intro i j ⟨e⟩
    have he : perm (e 0) (e 1) (e 2) (e 3) (e 4) = e := by
      funext a
      fin_cases a <;> rfl
    apply distinct i j (e 0) (e 1) (e 2) (e 3) (e 4)
    · rw [he]; exact e.toEquiv.injective
    · rw [he]; exact fun _ _ => e.map_rel_iff
  · change ∀ k, (∀ a b c, inf k a (sup k b c) = sup k (inf k a b) (inf k a c)) ↔ k ≠ 0 ∧ k ≠ 1
    decide
abbrev FiveElementLatticeClassification := @exercise_8

end Kaplansky.SetTheoryAndMetricSpaces.Section1_3
