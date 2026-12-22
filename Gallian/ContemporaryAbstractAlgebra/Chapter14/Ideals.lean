import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.NonUnitalSubring.Defs

noncomputable section
namespace Gallian.ContemporaryAbstractAlgebra.Chapter14
variable {R : Type*} [CommRing R]

def p277_l13 {A : Type*} [NonUnitalRing A] (S : Set A) : Prop :=
  (∃ T : NonUnitalSubring A, (T : Set A) = S) ∧ ∀ a ∈ S, ∀ r : A, r * a ∈ S ∧ a * r ∈ S
abbrev TwoSidedIdeal := @p277_l13

theorem theorem_14_1 {A : Type*} [NonUnitalRing A] (S : Set A) (hne : S.Nonempty)
    (hs : ∀ a ∈ S, ∀ b ∈ S, a - b ∈ S) (hm : ∀ a ∈ S, ∀ r : A, r * a ∈ S ∧ a * r ∈ S) :
    p277_l13 S := by
  obtain ⟨a, ha⟩ := hne
  have hz : (0 : A) ∈ S := by simpa using hs a ha a ha
  have hn : ∀ x ∈ S, -x ∈ S := fun x hx => by simpa using hs 0 hz x hx
  let T : NonUnitalSubring A := {
    carrier := S
    zero_mem' := hz
    neg_mem' := fun hx => hn _ hx
    add_mem' := fun {x y} hx hy => by simpa using hs x hx (-y) (hn y hy)
    mul_mem' := fun hx _ => (hm _ hx _).2 }
  exact ⟨⟨T, rfl⟩, hm⟩
abbrev IdealTest := @theorem_14_1

abbrev p282_l04 (I : Ideal R) := I.IsPrime
abbrev PrimeIdeal := @p282_l04

abbrev p282_l06 (I : Ideal R) := I.IsMaximal
abbrev MaximalIdeal := @p282_l06

theorem theorem_14_3 (I : Ideal R) : IsDomain (R ⧸ I) ↔ I.IsPrime := Ideal.Quotient.isDomain_iff_prime I
abbrev PrimeIdealQuotient := @theorem_14_3

theorem theorem_14_4 (I : Ideal R) : IsField (R ⧸ I) ↔ I.IsMaximal :=
  (Ideal.Quotient.maximal_ideal_iff_isField_quotient I).symm
abbrev MaximalIdealQuotient := @theorem_14_4

theorem exercise_14_15 {A : Type*} [Ring A] (I : Ideal A) (h : (1 : A) ∈ I) : I = ⊤ :=
  (Ideal.eq_top_iff_one I).mpr h
abbrev IdealContainsUnity := @exercise_14_15

theorem exercise_14_17 {A : Type*} [Ring A] (I : Ideal A) (x : A) (hx : x ∈ I) (hu : IsUnit x) :
    I = ⊤ := I.eq_top_of_isUnit_mem hx hu
abbrev IdealContainsUnit := @exercise_14_17

theorem exercise_14_27 {F : Type*} [Field F] (I : Ideal F) : I = ⊥ ∨ I = ⊤ := Ideal.eq_bot_or_top I
abbrev FieldIdeals := @exercise_14_27

theorem supplement_14_5 (I J P : Ideal R) (hp : P.IsPrime) (h : I * J ≤ P) :
    I ≤ P ∨ J ≤ P := hp.mul_le.mp h
abbrev PrimeIdealAndProduct := @supplement_14_5

theorem supplement_14_10 (a b : R) (ha : IsUnit a) (hb : IsNilpotent b) : IsUnit (a + b) :=
  hb.isUnit_add_left_of_commute ha (mul_comm b a)
abbrev UnitPlusNilpotent := @supplement_14_10

end Gallian.ContemporaryAbstractAlgebra.Chapter14
