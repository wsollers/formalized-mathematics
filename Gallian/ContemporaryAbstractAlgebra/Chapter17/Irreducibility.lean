import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Ideal.Quotient.Basic

noncomputable section
namespace Gallian.ContemporaryAbstractAlgebra.Chapter17
open Polynomial
variable {F : Type*} [Field F]

abbrev p320_l13 {D : Type*} [CommRing D] [IsDomain D] (f : D[X]) := Irreducible f
abbrev IrreduciblePolynomial := @p320_l13

def p320_l17 {D : Type*} [CommRing D] [IsDomain D] (f : D[X]) : Prop :=
  f ≠ 0 ∧ ¬ IsUnit f ∧ ¬ Irreducible f
abbrev ReduciblePolynomial := @p320_l17

theorem theorem_17_1 (f : F[X]) (h : f.natDegree = 2 ∨ f.natDegree = 3) :
    ¬ Irreducible f ↔ f.roots ≠ 0 :=
  not_congr (irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega))
abbrev LowDegreeRootCriterion := @theorem_17_1

abbrev p321_l29 (f : ℤ[X]) := f.content
abbrev Content := @p321_l29

abbrev p321_l32 (f : ℤ[X]) := f.IsPrimitive
abbrev PrimitivePolynomial := @p321_l32

theorem p325_l12 (q : ℕ) (hq : Nat.Prime q) : Irreducible (cyclotomic q ℚ) :=
  cyclotomic.irreducible_rat hq.pos
abbrev PrimeCyclotomicIrreducible := @p325_l12

theorem p326_l17 (f : F[X]) (hf : Irreducible f) :
    IsField (F[X] ⧸ Ideal.span ({f} : Set F[X])) :=
  (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp
    (PrincipalIdealRing.isMaximal_of_irreducible hf)
abbrev FieldFromIrreducible := @p326_l17

theorem p326_l21 (f g h : F[X]) (hf : Irreducible f) (hd : f ∣ g * h) : f ∣ g ∨ f ∣ h :=
  (UniqueFactorizationMonoid.irreducible_iff_prime.mp hf).dvd_or_dvd hd
abbrev IrreducibleDividesProduct := @p326_l21

theorem p328_l24 : UniqueFactorizationMonoid ℤ[X] := inferInstance
abbrev IntegerPolynomialFactorization := @p328_l24

end Gallian.ContemporaryAbstractAlgebra.Chapter17
