import Kaplansky.SetTheoryAndMetricSpaces.Section1_2.IndexedOperations

/-!
# Partial orders and bounds

Section 1.3, printed 9-11 (PDF 23-25). The three defining order axioms are
fields of a structure, not extra logical axioms. Carriers may be empty.
-/

set_option autoImplicit false

namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_3

open Section1_1
universe u

structure PartialOrderData (α : Type u) where
  le : α → α → Prop
  refl : ∀ a, le a a
  antisymm : ∀ {a b}, le a b → le b a → a = b
  trans : ∀ {a b c}, le a b → le b c → le a c
abbrev PartiallyOrderedSet := @PartialOrderData

variable {α : Type u}

theorem orderReflexivity (P : PartialOrderData α) (a : α) : P.le a a := P.refl a
abbrev OrderReflexivity := @orderReflexivity

theorem orderAntisymmetry (P : PartialOrderData α) {a b : α}
    (hab : P.le a b) (hba : P.le b a) : a = b := P.antisymm hab hba
abbrev OrderAntisymmetry := @orderAntisymmetry

theorem orderTransitivity (P : PartialOrderData α) {a b c : α}
    (hab : P.le a b) (hbc : P.le b c) : P.le a c := P.trans hab hbc
abbrev OrderTransitivity := @orderTransitivity

def strictComparison (P : PartialOrderData α) (a b : α) : Prop := P.le a b ∧ a ≠ b
abbrev StrictComparison := @strictComparison

def reversedComparison (P : PartialOrderData α) (a b : α) : Prop := P.le b a
abbrev ReversedComparison := @reversedComparison

def chain (P : PartialOrderData α) : Prop := ∀ a b, P.le a b ∨ P.le b a
abbrev Chain := @chain

def totallyUnordered (P : PartialOrderData α) : Prop := ∀ a b, P.le a b ↔ a = b
abbrev TotallyUnordered := @totallyUnordered

def equalityPartialOrder (α : Type u) : PartialOrderData α where
  le := Eq
  refl := Eq.refl
  antisymm := fun h _ => h
  trans := Eq.trans
abbrev EqualityPartialOrder := @equalityPartialOrder

def inducedPartialOrder (P : PartialOrderData α) (S : SetOf α) :
    PartialOrderData {x : α // S x} where
  le := fun a b => P.le a.val b.val
  refl := fun a => P.refl a.val
  antisymm := fun h k => Subtype.ext (P.antisymm h k)
  trans := P.trans
abbrev InducedPartialOrder := @inducedPartialOrder

theorem subsetInheritsChain (P : PartialOrderData α) (h : chain P) (S : SetOf α) :
    chain (inducedPartialOrder P S) := fun a b => h a.val b.val
abbrev SubsetInheritsChain := @subsetInheritsChain

def directlyAbove (P : PartialOrderData α) (a b : α) : Prop :=
  strictComparison P a b ∧ ¬ ∃ c, strictComparison P a c ∧ strictComparison P c b
abbrev DirectlyAbove := @directlyAbove

/-- Concrete carrier for the powerset of A, without forgetting the inclusion in A. -/
def subsetsOf (A : SetOf α) := {B : SetOf α // inclusion B A}

def powerSetPartialOrder (A : SetOf α) : PartialOrderData (subsetsOf A) where
  le := fun B C => inclusion B.val C.val
  refl := fun B => inclusionReflexivity B.val
  antisymm := fun h k => Subtype.ext (inclusionAntisymmetry h k)
  trans := inclusionTransitivity
abbrev PowerSetPartialOrder := @powerSetPartialOrder

def upperBound (P : PartialOrderData α) (S : SetOf α) (u : α) : Prop :=
  ∀ s, S s → P.le s u
abbrev UpperBound := @upperBound

def leastUpperBound (P : PartialOrderData α) (S : SetOf α) (u : α) : Prop :=
  upperBound P S u ∧ ∀ v, upperBound P S v → P.le u v
abbrev LeastUpperBound := @leastUpperBound

def lowerBound (P : PartialOrderData α) (S : SetOf α) (l : α) : Prop :=
  ∀ s, S s → P.le l s
abbrev LowerBound := @lowerBound

def greatestLowerBound (P : PartialOrderData α) (S : SetOf α) (l : α) : Prop :=
  lowerBound P S l ∧ ∀ v, lowerBound P S v → P.le v l
abbrev GreatestLowerBound := @greatestLowerBound

theorem leastUpperBoundUnique (P : PartialOrderData α) {S : SetOf α} {a b : α}
    (ha : leastUpperBound P S a) (hb : leastUpperBound P S b) : a = b :=
  P.antisymm (ha.2 b hb.1) (hb.2 a ha.1)
abbrev LeastUpperBoundUnique := @leastUpperBoundUnique

theorem greatestLowerBoundUnique (P : PartialOrderData α) {S : SetOf α} {a b : α}
    (ha : greatestLowerBound P S a) (hb : greatestLowerBound P S b) : a = b :=
  P.antisymm (hb.2 a ha.1) (ha.2 b hb.1)
abbrev GreatestLowerBoundUnique := @greatestLowerBoundUnique

def topElement (P : PartialOrderData α) (t : α) : Prop := ∀ a, P.le a t
abbrev TopElement := @topElement

def bottomElement (P : PartialOrderData α) (b : α) : Prop := ∀ a, P.le b a
abbrev BottomElement := @bottomElement

theorem wholeSetUpperBoundIffTop (P : PartialOrderData α) (u : α) :
    upperBound P (fun _ => True) u ↔ topElement P u :=
  ⟨fun h a => h a True.intro, fun h a _ => h a⟩
abbrev WholeSetUpperBoundIffTop := @wholeSetUpperBoundIffTop

def lowerSegment (P : PartialOrderData α) (S : SetOf α) : Prop :=
  ∀ x, S x → ∀ a, strictComparison P a x → S a
abbrev LowerSegment := @lowerSegment

def upperSegment (P : PartialOrderData α) (S : SetOf α) : Prop :=
  ∀ x, S x → ∀ a, strictComparison P x a → S a
abbrev UpperSegment := @upperSegment

def convexSubset (P : PartialOrderData α) (S : SetOf α) : Prop :=
  ∀ a b, S a → S b → ∀ x, strictComparison P a x → strictComparison P x b → S x
abbrev ConvexSubset := @convexSubset

def antichainSubset (P : PartialOrderData α) (S : SetOf α) : Prop :=
  totallyUnordered (inducedPartialOrder P S)
abbrev AntichainSubset := @antichainSubset

def subchain (P : PartialOrderData α) (S : SetOf α) : Prop :=
  chain (inducedPartialOrder P S)
abbrev Subchain := @subchain

/-- Exercise 1: the supplied assumptions define a strict order, not the conclusion. -/
def exercise_1 (r : α → α → Prop) (hirr : ∀ a, ¬ r a a)
    (htrans : ∀ {a b c}, r a b → r b c → r a c) : PartialOrderData α where
  le := fun a b => a = b ∨ r a b
  refl := fun a => Or.inl rfl
  antisymm := by
    intro a b hab hba
    cases hab with
    | inl h => exact h
    | inr h =>
      cases hba with
      | inl k => exact k.symm
      | inr k => exact False.elim (hirr a (htrans h k))
  trans := by
    intro a b c hab hbc
    cases hab with
    | inl h => subst b; exact hbc
    | inr h =>
      cases hbc with
      | inl k => subst c; exact Or.inr h
      | inr k => exact Or.inr (htrans h k)
abbrev StrictOrderGivesPartialOrder := @exercise_1

/-- Exercise 5: the underlying set may be empty, hence 'at most one'. -/
theorem exercise_5 (A : SetOf α) :
    chain (powerSetPartialOrder A) ↔ ∀ x y, A x → A y → x = y := by
  constructor
  · intro h x y hx hy
    let X : subsetsOf A := ⟨singleton x, fun z hz => hz ▸ hx⟩
    let Y : subsetsOf A := ⟨singleton y, fun z hz => hz ▸ hy⟩
    cases h X Y with
    | inl hxy => exact hxy x rfl
    | inr hyx => exact (hyx y rfl).symm
  · intro h B C
    classical
    by_cases hb : ∃ x, B.val x
    · obtain ⟨x, hx⟩ := hb
      exact Or.inr fun y hy => (h x y (B.property x hx) (C.property y hy)) ▸ hx
    · exact Or.inl fun x hx => False.elim (hb ⟨x, hx⟩)
abbrev PowerSetChainIffAtMostOneElement := @exercise_5

end Kaplansky.SetTheoryAndMetricSpaces.Section1_3
