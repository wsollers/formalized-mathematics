import Mathlib.RingTheory.IntegralDomain
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.Idempotent

noncomputable section
namespace Gallian.ContemporaryAbstractAlgebra.Chapter13

def p264_l14 {R : Type*} [NonUnitalCommRing R] (a : R) : Prop :=
  a ≠ 0 ∧ ∃ b : R, b ≠ 0 ∧ a * b = 0
abbrev ZeroDivisor := @p264_l14

abbrev p264_l17 (A : Type*) [CommRing A] := IsDomain A
abbrev IntegralDomain := @p264_l17

theorem p264_l20 {A : Type*} [CommRing A] [IsDomain A] (a b : A) :
    a * b = 0 ↔ a = 0 ∨ b = 0 := mul_eq_zero
abbrev ZeroProduct := @p264_l20

theorem example_13_5 (q : ℕ) [Fact q.Prime] : IsDomain (ZMod q) := inferInstance
abbrev PrimeResidueDomain := @example_13_5

theorem example_13_8 : ¬ IsDomain (ℤ × ℤ) := by
  intro h
  have he : ((1, 0) : ℤ × ℤ) * (0, 1) = 0 := by decide
  exact (by decide : ¬ (((1, 0) : ℤ × ℤ) = 0 ∨ ((0, 1) : ℤ × ℤ) = 0)) (mul_eq_zero.mp he)
abbrev IntegerProductNotDomain := @example_13_8

theorem theorem_13_1 {A : Type*} [CommRing A] [IsDomain A] (a b c : A) (ha : a ≠ 0)
    (h : a * b = a * c) : b = c := mul_left_cancel₀ ha h
abbrev CancelNonzeroFactor := @theorem_13_1

abbrev p265_l35 (A : Type*) := Field A
abbrev FieldStructure := @p265_l35

theorem theorem_13_2 (A : Type*) [CommRing A] [IsDomain A] [Finite A] : IsField A :=
  Finite.isField_of_domain A
abbrev FiniteDomainsAreFields := @theorem_13_2

theorem p266_l23 (q : ℕ) [Fact q.Prime] : Nonempty (Field (ZMod q)) := ⟨inferInstance⟩
abbrev PrimeResidueField := @p266_l23

def p267_l111 (R : Type*) [NonUnitalRing R] (n : ℕ) : Prop :=
  ∀ k : ℕ, (∀ x : R, k • x = 0) ↔ n ∣ k
abbrev RingCharacteristic := @p267_l111

theorem theorem_13_3 (R : Type*) [Ring R] : ringChar R = addOrderOf (1 : R) := by
  letI := CharP.addOrderOf_one R
  exact ringChar.eq R _
abbrev CharacteristicAsAdditiveOrder := @theorem_13_3

theorem theorem_13_4 (R : Type*) [CommRing R] [IsDomain R] :
    Nat.Prime (ringChar R) ∨ ringChar R = 0 := CharP.char_is_prime_or_zero R _
abbrev DomainCharacteristic := @theorem_13_4

theorem exercise_13_15 {R : Type*} [CommRing R] [IsDomain R] (a : R) :
    IsNilpotent a ↔ a = 0 := isNilpotent_iff_eq_zero
abbrev OnlyZeroNilpotent := @exercise_13_15

theorem exercise_13_37 {R : Type*} [CommRing R] (x : R) (h : x * x = x) :
    (1 - x) * (1 - x) = 1 - x := by rw [sub_mul, one_mul, mul_sub, mul_one, h, sub_self, sub_zero]
abbrev ComplementaryIdempotent := @exercise_13_37

theorem exercise_13_47 (K : Type*) [Field K] [Fintype K] :
    ∃ (p : ℕ), CharP K p ∧ ∃ n : ℕ+, Nat.Prime p ∧ Fintype.card K = p ^ (n : ℕ) :=
  FiniteField.card' K
abbrev FiniteFieldPrimePower := @exercise_13_47

end Gallian.ContemporaryAbstractAlgebra.Chapter13
