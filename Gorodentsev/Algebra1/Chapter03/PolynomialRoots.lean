import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.IntegralDomain
import Mathlib.FieldTheory.Finite.Basic

noncomputable section
open Polynomial
namespace Gorodentsev.Algebra1.Chapter03

theorem p061_l16 {R : Type*} [CommRing R] (f : PowerSeries R) :
    IsUnit f ↔ IsUnit (PowerSeries.constantCoeff f) := PowerSeries.isUnit_iff_constantCoeff
abbrev InvertibleSeries := @p061_l16

abbrev definition_3_4 {R : Type*} [CommRing R] (f : R[X]) (a : R) := f.IsRoot a
abbrev RootOfPolynomial := @definition_3_4

theorem p068_l07 {R : Type*} [CommRing R] (f : R[X]) (a : R) :
    f.IsRoot a ↔ X - C a ∣ f := dvd_iff_isRoot.symm
abbrev LinearFactorTest := @p068_l07

theorem exercise_3_9 {K : Type*} [Field K] (f : K[X]) (h : 2 ≤ f.natDegree) (h' : f.natDegree ≤ 3) :
    Irreducible f ↔ f.roots = 0 := irreducible_iff_roots_eq_zero_of_degree_le_three h h'
abbrev QuadraticOrCubic := @exercise_3_9

theorem corollary_3_2 {R : Type*} [CommRing R] [IsDomain R] {f : R[X]} (hf : f ≠ 0)
    (s : Finset R) (h : ∀ x ∈ s, f.IsRoot x) : s.card ≤ f.natDegree := by
  by_contra! hlt
  exact hf (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' f s h hlt)
abbrev DistinctRootBound := @corollary_3_2

theorem corollary_3_3 {R : Type*} [CommRing R] [IsDomain R] (f g : R[X]) (n : ℕ)
    (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n) (s : Finset R) (hn : n < s.card)
    (h : ∀ a ∈ s, f.eval a = g.eval a) : f = g :=
  eq_of_natDegree_lt_card_of_eval_eq' f g s h (lt_of_le_of_lt (max_le hf hg) hn)
abbrev PolynomialAgreement := @corollary_3_3

theorem theorem_3_2 {K : Type*} [Field K] (H : Subgroup Kˣ) [Finite H] : IsCyclic H := inferInstance
abbrev FiniteMultiplicativeSubgroup := @theorem_3_2

end Gorodentsev.Algebra1.Chapter03
