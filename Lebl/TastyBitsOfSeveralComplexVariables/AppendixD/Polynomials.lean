import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixD
open Polynomial

section
variable {R : Type*} [CommRing R] [nt : Nontrivial R]
include nt

theorem p226_l31 (p : R[X]) :
    p = ∑ i ∈ Finset.range (p.natDegree + 1), C (p.coeff i) * X ^ i :=
  p.as_sum_range_C_mul_X_pow
abbrev FiniteCoefficientExpansion := @p226_l31

theorem p226_l33 (k : ℕ) (c : ℕ → R) (h : c k ≠ 0) :
    let p := ∑ i ∈ Finset.range (k + 1), C (c i) * X ^ i
    p.degree = (k : WithBot ℕ) ∧ p.leadingCoeff = c k := by
  let p := ∑ i ∈ Finset.range (k + 1), C (c i) * X ^ i
  have top : p.coeff k = c k := by
    simp [p, finsetSum_coeff, coeff_C_mul_X_pow]
  have bound : p.natDegree ≤ k := by
    unfold p
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_C_mul_le _ _).trans
      ((natDegree_X_pow_le i).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  have d : p.degree = k := degree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_degree_le.mp bound) (top.trans_ne h)
  refine ⟨d, ?_⟩
  change p.coeff p.natDegree = c k
  rw [natDegree_eq_of_degree_eq_some d, top]
abbrev TopCoefficientDeterminesDegree := @p226_l33

theorem p226_l34 (p : R[X]) : p.Monic ↔ p.leadingCoeff = 1 := Iff.rfl
abbrev MonicCriterion := @p226_l34

end

def p227_l02 (R : Type*) [CommRing R] [Nontrivial R] : CommRing R[X] := inferInstance
abbrev PolynomialRing := @p227_l02

def p227_l03 (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) :
    CommRing (MvPolynomial (Fin n) R) := inferInstance
abbrev SeveralVariablePolynomialRing := @p227_l03

theorem p227_l02_nontrivial (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) :
    Nontrivial R[X] ∧ Nontrivial (MvPolynomial (Fin n) R) :=
  ⟨inferInstance, inferInstance⟩
abbrev PolynomialRingsNontrivial := @p227_l02_nontrivial

theorem p227_l04 (p : ℂ[X]) (h : 0 < p.degree) : ∃ z : ℂ, p.eval z = 0 :=
  Complex.exists_root h
abbrev NonconstantComplexPolynomialRoot := p227_l04

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixD
