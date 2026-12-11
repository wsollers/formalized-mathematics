import Kaplansky.SetTheoryAndMetricSpaces.Section1_3.Order

/-!
# Lattices

Printed 12-14 (PDF 26-28). The source definition asserts existence of pair
bounds. `LatticeOperations` records chosen representatives; existence of these
operations is proved equivalent to the source definition.
-/

set_option autoImplicit false

namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_3

universe u
variable {α : Type u}

def pairSet (a b : α) : SetOf α := fun x => x = a ∨ x = b

def lattice (P : PartialOrderData α) : Prop :=
  ∀ a b, (∃ u, leastUpperBound P (pairSet a b) u) ∧
    ∃ l, greatestLowerBound P (pairSet a b) l
abbrev Lattice := @lattice

structure LatticeOperations (P : PartialOrderData α) where
  join : α → α → α
  meet : α → α → α
  le_join_left : ∀ a b, P.le a (join a b)
  le_join_right : ∀ a b, P.le b (join a b)
  join_le : ∀ a b c, P.le a c → P.le b c → P.le (join a b) c
  meet_le_left : ∀ a b, P.le (meet a b) a
  meet_le_right : ∀ a b, P.le (meet a b) b
  le_meet : ∀ a b c, P.le c a → P.le c b → P.le c (meet a b)

def join {P : PartialOrderData α} (O : LatticeOperations P) := O.join
abbrev Join := @join

def meet {P : PartialOrderData α} (O : LatticeOperations P) := O.meet
abbrev Meet := @meet

theorem operationsGiveLattice {P : PartialOrderData α} (O : LatticeOperations P) :
    lattice P := by
  intro a b
  constructor
  · refine ⟨O.join a b, ?_, ?_⟩
    · intro x hx
      exact hx.elim (fun h => h ▸ O.le_join_left a b) (fun h => h ▸ O.le_join_right a b)
    · intro c hc
      exact O.join_le a b c (hc a (Or.inl rfl)) (hc b (Or.inr rfl))
  · refine ⟨O.meet a b, ?_, ?_⟩
    · intro x hx
      exact hx.elim (fun h => h ▸ O.meet_le_left a b) (fun h => h ▸ O.meet_le_right a b)
    · intro c hc
      exact O.le_meet a b c (hc a (Or.inl rfl)) (hc b (Or.inr rfl))

noncomputable def chooseLatticeOperations (P : PartialOrderData α) (h : lattice P) :
    LatticeOperations P where
  join := fun a b => Classical.choose (h a b).1
  meet := fun a b => Classical.choose (h a b).2
  le_join_left := fun a b => (Classical.choose_spec (h a b).1).1 a (Or.inl rfl)
  le_join_right := fun a b => (Classical.choose_spec (h a b).1).1 b (Or.inr rfl)
  join_le := by
    intro a b c hac hbc
    apply (Classical.choose_spec (h a b).1).2 c
    intro x hx
    exact hx.elim (fun h => h ▸ hac) (fun h => h ▸ hbc)
  meet_le_left := fun a b => (Classical.choose_spec (h a b).2).1 a (Or.inl rfl)
  meet_le_right := fun a b => (Classical.choose_spec (h a b).2).1 b (Or.inr rfl)
  le_meet := by
    intro a b c hca hcb
    apply (Classical.choose_spec (h a b).2).2 c
    intro x hx
    exact hx.elim (fun h => h ▸ hca) (fun h => h ▸ hcb)

theorem latticeIffOperations (P : PartialOrderData α) :
    lattice P ↔ Nonempty (LatticeOperations P) :=
  ⟨fun h => ⟨chooseLatticeOperations P h⟩, fun ⟨O⟩ => operationsGiveLattice O⟩

def completeLattice (P : PartialOrderData α) : Prop :=
  lattice P ∧ ∀ S : SetOf α, (∃ u, leastUpperBound P S u) ∧
    ∃ l, greatestLowerBound P S l
abbrev CompleteLattice := @completeLattice

def distributiveLattice {P : PartialOrderData α} (O : LatticeOperations P) : Prop :=
  (∀ a b c, O.meet a (O.join b c) = O.join (O.meet a b) (O.meet a c)) ∧
  (∀ a b c, O.join a (O.meet b c) = O.meet (O.join a b) (O.join a c))
abbrev DistributiveLattice := @distributiveLattice

def complementOfElement {P : PartialOrderData α} (O : LatticeOperations P)
    (zero one a b : α) : Prop := O.meet a b = zero ∧ O.join a b = one
abbrev ComplementOfElement := @complementOfElement

def complementedLattice {P : PartialOrderData α} (O : LatticeOperations P) : Prop :=
  ∃ zero one, bottomElement P zero ∧ topElement P one ∧
    ∀ a, ∃ b, complementOfElement O zero one a b
abbrev ComplementedLattice := @complementedLattice

def booleanAlgebra {P : PartialOrderData α} (O : LatticeOperations P) : Prop :=
  complementedLattice O ∧ distributiveLattice O
abbrev BooleanAlgebra := @booleanAlgebra

def conditionallyCompleteLattice (P : PartialOrderData α) : Prop :=
  lattice P ∧ ∀ S : SetOf α, (∃ x, S x) →
    ((∃ u, upperBound P S u) → ∃ u, leastUpperBound P S u) ∧
    ((∃ l, lowerBound P S l) → ∃ l, greatestLowerBound P S l)
abbrev ConditionallyCompleteLattice := @conditionallyCompleteLattice

theorem meetComm {P : PartialOrderData α} (O : LatticeOperations P) (a b : α) :
    O.meet a b = O.meet b a :=
  P.antisymm (O.le_meet b a _ (O.meet_le_right a b) (O.meet_le_left a b))
    (O.le_meet a b _ (O.meet_le_right b a) (O.meet_le_left b a))

theorem joinComm {P : PartialOrderData α} (O : LatticeOperations P) (a b : α) :
    O.join a b = O.join b a :=
  P.antisymm (O.join_le a b _ (O.le_join_right b a) (O.le_join_left b a))
    (O.join_le b a _ (O.le_join_right a b) (O.le_join_left a b))

theorem meetEqLeft {P : PartialOrderData α} (O : LatticeOperations P) {a b : α}
    (h : P.le a b) : O.meet a b = a :=
  P.antisymm (O.meet_le_left a b) (O.le_meet a b a (P.refl a) h)

theorem joinEqRight {P : PartialOrderData α} (O : LatticeOperations P) {a b : α}
    (h : P.le a b) : O.join a b = b :=
  P.antisymm (O.join_le a b b h (P.refl b)) (O.le_join_right a b)

def dualOrder (P : PartialOrderData α) : PartialOrderData α where
  le := fun a b => P.le b a
  refl := P.refl
  antisymm := fun h k => P.antisymm k h
  trans := fun h k => P.trans k h

def dualOperations {P : PartialOrderData α} (O : LatticeOperations P) :
    LatticeOperations (dualOrder P) where
  join := O.meet
  meet := O.join
  le_join_left := O.meet_le_left
  le_join_right := O.meet_le_right
  join_le := O.le_meet
  meet_le_left := O.le_join_left
  meet_le_right := O.le_join_right
  le_meet := O.join_le

theorem joinDistributesOfMeet {P : PartialOrderData α} (O : LatticeOperations P)
    (h : ∀ a b c, O.meet a (O.join b c) = O.join (O.meet a b) (O.meet a c)) :
    ∀ a b c, O.join a (O.meet b c) = O.meet (O.join a b) (O.join a c) := by
  intro a b c
  apply P.antisymm
  · apply O.join_le
    · exact O.le_meet _ _ _ (O.le_join_left a b) (O.le_join_left a c)
    · exact O.le_meet _ _ _ (P.trans (O.meet_le_left b c) (O.le_join_right a b))
        (P.trans (O.meet_le_right b c) (O.le_join_right a c))
  · rw [h (O.join a b) a c]
    apply O.join_le
    · exact P.trans (O.meet_le_right (O.join a b) a) (O.le_join_left a (O.meet b c))
    · rw [meetComm O (O.join a b) c, h c a b]
      apply O.join_le
      · exact P.trans (O.meet_le_right c a) (O.le_join_left a (O.meet b c))
      · rw [meetComm O c b]
        exact O.le_join_right a (O.meet b c)

theorem distributiveLawsEquivalent {P : PartialOrderData α} (O : LatticeOperations P) :
    (∀ a b c, O.meet a (O.join b c) = O.join (O.meet a b) (O.meet a c)) ↔
    (∀ a b c, O.join a (O.meet b c) = O.meet (O.join a b) (O.join a c)) :=
  ⟨joinDistributesOfMeet O, joinDistributesOfMeet (dualOperations O)⟩
abbrev DistributiveLawsEquivalent := @distributiveLawsEquivalent

theorem complementLe {P : PartialOrderData α} (O : LatticeOperations P)
    (hd : distributiveLattice O) {zero one a b c : α}
    (hzero : bottomElement P zero) (hone : topElement P one)
    (hb : complementOfElement O zero one a b)
    (hc : complementOfElement O zero one a c) : P.le b c := by
  have h : b = O.meet b c := by
    calc
      b = O.meet b one := (meetEqLeft O (hone b)).symm
      _ = O.meet b (O.join a c) := congrArg (O.meet b) hc.2.symm
      _ = O.join (O.meet b a) (O.meet b c) := hd.1 b a c
      _ = O.join zero (O.meet b c) := by rw [meetComm O b a, hb.1]
      _ = O.meet b c := joinEqRight O (hzero _)
  rw [h]
  exact O.meet_le_right b c

theorem exercise_9 {P : PartialOrderData α} (O : LatticeOperations P)
    (hd : distributiveLattice O) {zero one a b c : α}
    (hzero : bottomElement P zero) (hone : topElement P one)
    (hb : complementOfElement O zero one a b)
    (hc : complementOfElement O zero one a c) : b = c :=
  P.antisymm (complementLe O hd hzero hone hb hc) (complementLe O hd hzero hone hc hb)
abbrev ComplementIsUniqueInDistributiveLattice := @exercise_9

/-- The supremum of all lower bounds is an infimum, including for the empty S. -/
theorem supremumOfLowerBounds (P : PartialOrderData α) (S : SetOf α) {l : α}
    (h : leastUpperBound P (lowerBound P S) l) : greatestLowerBound P S l := by
  constructor
  · intro s hs
    exact h.2 s (fun b hb => hb s hs)
  · intro b hb
    exact h.1 b hb

theorem exercise_10 (P : PartialOrderData α)
    (hsup : ∀ S : SetOf α, ∃ u, leastUpperBound P S u)
    (_hbottom : ∃ b, bottomElement P b) : completeLattice P := by
  have hbounds : ∀ S : SetOf α,
      (∃ u, leastUpperBound P S u) ∧ ∃ l, greatestLowerBound P S l := by
    intro S
    obtain ⟨l, hl⟩ := hsup (lowerBound P S)
    exact ⟨hsup S, l, supremumOfLowerBounds P S hl⟩
  exact ⟨fun a b => hbounds (pairSet a b), hbounds⟩
abbrev AllSupremaGiveCompleteness := @exercise_10

/-- Nonempty bounded subsets: the source's empty-set omission is corrected. -/
theorem exercise_11 (P : PartialOrderData α) (_hlattice : lattice P)
    (hsup : ∀ S : SetOf α, (∃ x, S x) → (∃ u, upperBound P S u) →
      ∃ u, leastUpperBound P S u)
    (S : SetOf α) (hne : ∃ x, S x) (hbelow : ∃ l, lowerBound P S l) :
    ∃ l, greatestLowerBound P S l := by
  obtain ⟨s, hs⟩ := hne
  obtain ⟨l, hl⟩ := hsup (lowerBound P S) hbelow ⟨s, fun b hb => hb s hs⟩
  exact ⟨l, supremumOfLowerBounds P S hl⟩
abbrev ConditionalSupremaGiveInfima := @exercise_11

end Kaplansky.SetTheoryAndMetricSpaces.Section1_3
