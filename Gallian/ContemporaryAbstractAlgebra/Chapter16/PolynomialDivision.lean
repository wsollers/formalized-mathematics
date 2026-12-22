import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.PrincipalIdealDomain

noncomputable section
namespace Gallian.ContemporaryAbstractAlgebra.Chapter16
open Polynomial
variable {F : Type*} [Field F]

abbrev p308_l17 (R : Type*) [CommRing R] := Polynomial R
abbrev UnitalPolynomialRing := @p308_l17

theorem theorem_16_1 (D : Type*) [CommRing D] [IsDomain D] : IsDomain D[X] := inferInstance
abbrev PolynomialDomain := @theorem_16_1

theorem theorem_16_2 (f g : F[X]) (hg : g ≠ 0) :
    ∃! qr : F[X] × F[X], f = g * qr.1 + qr.2 ∧ qr.2.degree < g.degree := by
  refine ⟨(f / g, f % g), ⟨(EuclideanDomain.div_add_mod f g).symm, degree_mod_lt f hg⟩, ?_⟩
  rintro ⟨q, r⟩ ⟨he, hr⟩
  change f = g * q + r at he
  have hm : f % g = r := by
    rw [he, Polynomial.add_mod, EuclideanDomain.mod_eq_zero.mpr (dvd_mul_right g q),
      zero_add, (Polynomial.mod_eq_self_iff hg).mpr hr]
  have hq : g * q = g * (f / g) := by
    suffices h : g * q + r = g * (f / g) + r from add_right_cancel h
    exact he.symm.trans (by rw [← hm, EuclideanDomain.div_add_mod])
  exact Prod.ext (mul_left_cancel₀ hg hq) hm.symm
abbrev PolynomialDivision := @theorem_16_2

theorem p313_l19 (f : F[X]) (a : F) : f % (X - C a) = C (f.eval a) :=
  mod_X_sub_C_eq_C_eval f a
abbrev RemainderByLinearFactor := @p313_l19

theorem p313_l21 (f : F[X]) (a : F) : f.IsRoot a ↔ X - C a ∣ f := dvd_iff_isRoot.symm
abbrev LinearFactorCriterion := @p313_l21

theorem p314_l03 (f : F[X]) : f.roots.card ≤ f.natDegree := card_roots' f
abbrev RootCountWithMultiplicity := @p314_l03

abbrev p314_l29 (A : Type*) [CommRing A] [IsDomain A] := IsPrincipalIdealRing A
abbrev PrincipalIdealDomain := @p314_l29

theorem theorem_16_3 (K : Type*) [Field K] : IsPrincipalIdealRing K[X] := inferInstance
abbrev PolynomialPrincipalIdeals := @theorem_16_3

theorem exercise_16_5 (f : F[X]) (a : F) : f % (X - C a) = C (f.eval a) := p313_l19 f a
abbrev RemainderExercise := @exercise_16_5

theorem exercise_16_7 (f : F[X]) (a : F) : f.IsRoot a ↔ X - C a ∣ f := p313_l21 f a
abbrev FactorExercise := @exercise_16_7

end Gallian.ContemporaryAbstractAlgebra.Chapter16
