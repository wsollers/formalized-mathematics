import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Ideal.Operations

noncomputable section
namespace Gallian.ContemporaryAbstractAlgebra.Chapter18
open Polynomial
variable {D : Type*} [CommRing D] [IsDomain D]

abbrev p337_l13 (a b : D) := Associated a b
abbrev Associates := @p337_l13

abbrev p337_l15 (a : D) := Irreducible a
abbrev IrreducibleElement := @p337_l15

abbrev p337_l17 (a : D) := Prime a
abbrev PrimeElement := @p337_l17

theorem theorem_18_1 (a : D) (ha : Prime a) : Irreducible a := ha.irreducible
abbrev PrimeImpliesIrreducible := @theorem_18_1

theorem theorem_18_2 [IsPrincipalIdealRing D] (a : D) : Irreducible a ↔ Prime a :=
  UniqueFactorizationMonoid.irreducible_iff_prime
abbrev PrimeIffIrreducibleInPID := @theorem_18_2

abbrev p343_l08 (A : Type*) [CommRing A] [IsDomain A] := UniqueFactorizationMonoid A
abbrev UniqueFactorizationDomain := @p343_l08

theorem theorem_18_3 [IsPrincipalIdealRing D] : UniqueFactorizationMonoid D := inferInstance
abbrev PrincipalIdealsGiveFactorization := @theorem_18_3

theorem p346_l03 (K : Type*) [Field K] : UniqueFactorizationMonoid K[X] := inferInstance
abbrev FieldPolynomialFactorization := @p346_l03

def p346_l29 (δ : D → ℕ) : Prop :=
  (∀ a b : D, a ≠ 0 → b ≠ 0 → δ a ≤ δ (a * b)) ∧
  ∀ a b : D, b ≠ 0 → ∃ q r : D, a = b * q + r ∧ (r = 0 ∨ δ r < δ b)
abbrev EuclideanMeasure := @p346_l29

theorem theorem_18_4 (δ : D → ℕ) (h : p346_l29 δ) (I : Ideal D) :
    ∃ a : D, I = Ideal.span ({a} : Set D) := by
  classical
  by_cases hn : ∃ n : ℕ, ∃ a ∈ I, a ≠ (0 : D) ∧ δ a = n
  · obtain ⟨b, hb, hne, hδ⟩ := Nat.find_spec hn
    refine ⟨b, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem I).mpr hb)⟩
    intro a ha
    obtain ⟨q, r, he, hr⟩ := h.2 a b hne
    have hri : r ∈ I := by
      have hsub := I.sub_mem ha (I.mul_mem_right q hb)
      rwa [he, add_sub_cancel_left] at hsub
    have hz : r = 0 := hr.elim id fun hlt => by
      by_contra hnr
      have hmin : Nat.find hn ≤ δ r := Nat.find_min' hn ⟨r, hri, hnr, rfl⟩
      rw [hδ] at hlt
      exact not_lt_of_ge hmin hlt
    exact Ideal.mem_span_singleton.mpr ⟨q, by rw [he, hz, add_zero]⟩
  · refine ⟨0, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem I).mpr I.zero_mem)⟩
    intro a ha
    have hz : a = 0 := by
      by_contra hne
      exact hn ⟨δ a, a, ha, hne, rfl⟩
    rw [hz]
    exact Ideal.zero_mem _
abbrev EuclideanImpliesPrincipal := @theorem_18_4

theorem p348_l25 (A : Type*) [EuclideanDomain A] : UniqueFactorizationMonoid A := inferInstance
abbrev EuclideanImpliesUniqueFactorization := @p348_l25

theorem theorem_18_5 [UniqueFactorizationMonoid D] : UniqueFactorizationMonoid D[X] := inferInstance
abbrev PolynomialUFD := @theorem_18_5

theorem exercise_18_39 [UniqueFactorizationMonoid D] (a : D) : Irreducible a ↔ Prime a :=
  UniqueFactorizationMonoid.irreducible_iff_prime
abbrev PrimeIffIrreducibleInUFD := @exercise_18_39

theorem supplement_18_9 {R : Type*} [Ring R] (u : Rˣ) :
    ∃ f : R ≃+* R, ∀ x : R, f x = ↑u * x * ↑(u⁻¹) := by
  let f : R ≃+* R := {
    toFun := fun x => ↑u * x * ↑(u⁻¹)
    invFun := fun x => ↑(u⁻¹) * x * ↑u
    left_inv := fun x => by simp [mul_assoc]
    right_inv := fun x => by simp [mul_assoc]
    map_mul' := fun x y => by simp [mul_assoc]
    map_add' := fun x y => by simp [mul_add, add_mul] }
  exact ⟨f, fun _ => rfl⟩
abbrev UnitConjugation := @supplement_18_9

end Gallian.ContemporaryAbstractAlgebra.Chapter18
