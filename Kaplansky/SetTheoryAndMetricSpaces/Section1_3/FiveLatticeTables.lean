import Kaplansky.SetTheoryAndMetricSpaces.Section1_3.FiveLattices

/-! Generated operation tables for Exercise 8; all laws are kernel-checked. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_3
universe u

def fiveJoin (k a b : Fin 5) : Fin 5 :=
  match k.val, a.val, b.val with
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

def fiveMeet (k a b : Fin 5) : Fin 5 :=
  match k.val, a.val, b.val with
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

theorem fiveOperationLaws : ∀ k : Fin 5,
    (∀ a b, (fiveCanonicalOrder k).le a (fiveJoin k a b)) ∧
    (∀ a b, (fiveCanonicalOrder k).le b (fiveJoin k a b)) ∧
    (∀ a b c, (fiveCanonicalOrder k).le a c → (fiveCanonicalOrder k).le b c →
      (fiveCanonicalOrder k).le (fiveJoin k a b) c) ∧
    (∀ a b, (fiveCanonicalOrder k).le (fiveMeet k a b) a) ∧
    (∀ a b, (fiveCanonicalOrder k).le (fiveMeet k a b) b) ∧
    (∀ a b c, (fiveCanonicalOrder k).le c a → (fiveCanonicalOrder k).le c b →
      (fiveCanonicalOrder k).le c (fiveMeet k a b)) := by
  unfold fiveCanonicalOrder
  decide

def fiveCanonicalOperations (k : Fin 5) : LatticeOperations (fiveCanonicalOrder k) where
  join := fiveJoin k
  meet := fiveMeet k
  le_join_left := (fiveOperationLaws k).1
  le_join_right := (fiveOperationLaws k).2.1
  join_le := (fiveOperationLaws k).2.2.1
  meet_le_left := (fiveOperationLaws k).2.2.2.1
  meet_le_right := (fiveOperationLaws k).2.2.2.2.1
  le_meet := (fiveOperationLaws k).2.2.2.2.2

theorem fiveDistributivity : ∀ k : Fin 5,
    distributiveLattice (fiveCanonicalOperations k) ↔ k ≠ 0 ∧ k ≠ 1 := by
  unfold distributiveLattice
  dsimp only [fiveCanonicalOperations]
  decide

-- Hand-written source theorem follows the generated tables.
theorem exercise_8 {α : Type u} (P : PartialOrderData α) (hl : lattice P)
    (e : Fin 5 → α) (hinj : ∀ i j, e i = e j → i = j)
    (hsurj : ∀ a, ∃ i, e i = a) :
    (∃ k, Nonempty (OrderIsomorphism (fiveCanonicalOrder k) P)) ∧
    (∀ k l, Nonempty (OrderIsomorphism (fiveCanonicalOrder k) (fiveCanonicalOrder l)) → k = l) ∧
    (∀ k, lattice (fiveCanonicalOrder k) ∧
      (distributiveLattice (fiveCanonicalOperations k) ↔ k ≠ 0 ∧ k ≠ 1)) := by
  let Q : PartialOrderData (Fin 5) := {
    le := fun i j => P.le (e i) (e j)
    refl := fun i => P.refl (e i)
    antisymm := fun h h' => hinj _ _ (P.antisymm h h')
    trans := P.trans }
  let g : OrderIsomorphism Q P := ⟨e, hinj, hsurj, fun _ _ => Iff.rfl⟩
  obtain ⟨k, ⟨f⟩⟩ := fiveFinLatticeClassification Q (orderIsomorphismReflectsLattice g hl)
  refine ⟨⟨k, ⟨⟨fun i => e (f.toFun i), ?_, ?_, f.map_le_iff⟩⟩⟩,
    fiveCanonicalDistinct, fun k => ⟨operationsGiveLattice (fiveCanonicalOperations k),
      fiveDistributivity k⟩⟩
  · intro i j h
    exact f.injective i j (hinj _ _ h)
  · intro a
    obtain ⟨i, hi⟩ := hsurj a
    obtain ⟨j, hj⟩ := f.surjective i
    exact ⟨j, by rw [hj, hi]⟩
abbrev FiveElementLatticeClassification := @exercise_8

end Kaplansky.SetTheoryAndMetricSpaces.Section1_3
