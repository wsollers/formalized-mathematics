import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.SumTwoSquares

noncomputable section
open Polynomial
namespace Aluffi.AlgebraChapter0.Chapter05

theorem lemma_5_1_3 (R : Type*) [CommRing R] [IsNoetherianRing R] : IsNoetherianRing R[X] :=
  Polynomial.isNoetherianRing
abbrev HilbertBasis := @lemma_5_1_3

theorem lemma_5_1_7 {R : Type*} [CommRing R] [IsDomain R] {a : R} (h : Prime a) : Irreducible a :=
  h.irreducible
abbrev PrimeImpliesIrreducible := @lemma_5_1_7

theorem lemma_5_2_4 {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {a : R} (h : Irreducible a) : Prime a := UniqueFactorizationMonoid.irreducible_iff_prime.mp h
abbrev IrreducibleImpliesPrime := @lemma_5_2_4

theorem proposition_5_2_6 (R : Type*) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] :
    UniqueFactorizationMonoid R := inferInstance
abbrev PrincipalToFactorial := @proposition_5_2_6

theorem proposition_5_2_8 (R : Type*) [EuclideanDomain R] : IsPrincipalIdealRing R := inferInstance
abbrev EuclideanToPrincipal := @proposition_5_2_8

theorem lemma_5_3_1 {Z : Type*} [PartialOrder Z] [Nonempty Z]
    (h : ∀ c : Set Z, IsChain (· ≤ ·) c → BddAbove c) : ∃ x : Z, IsMax x := zorn_le h
abbrev ZornMaximality := @lemma_5_3_1

theorem proposition_5_3_5 {R : Type*} [CommRing R] (I : Ideal R) (h : I ≠ ⊤) :
    ∃ M : Ideal R, M.IsMaximal ∧ I ≤ M := Ideal.exists_le_maximal I h
abbrev MaximalIdealExtension := @proposition_5_3_5

theorem theorem_5_4_14 (R : Type*) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] :
    UniqueFactorizationMonoid R[X] := Polynomial.uniqueFactorizationMonoid
abbrev PolynomialFactorial := @theorem_5_4_14

theorem lemma_5_5_1 {R : Type*} [CommRing R] [IsDomain R] {f : R[X]} (h : f ≠ 0) :
    (f.roots.card : WithBot ℕ) ≤ f.degree := Polynomial.card_roots h
abbrev RootMultiplicityBound := @lemma_5_5_1

theorem corollary_5_5_2 {R : Type*} [CommRing R] [IsDomain R] [Infinite R] (f g : R[X]) :
    f = g ↔ ∀ x, f.eval x = g.eval x := ⟨by rintro rfl x; rfl, Polynomial.funext⟩
abbrev EvaluationExtensionality := @corollary_5_5_2

theorem proposition_5_5_3 {K : Type*} [Field K] (f : K[X]) (lo : 2 ≤ f.natDegree) (hi : f.natDegree ≤ 3) :
    Irreducible f ↔ f.roots = 0 := irreducible_iff_roots_eq_zero_of_degree_le_three lo hi
abbrev LowDegreeIrreducibility := @proposition_5_5_3

theorem proposition_5_5_11 (K : Type*) [Field K] [IsAlgClosed K] : Infinite K := inferInstance
abbrev AlgebraicallyClosedInfinite := @proposition_5_5_11

theorem theorem_5_5_12 : IsAlgClosed ℂ := Complex.isAlgClosed
abbrev ComplexAlgebraicClosure := @theorem_5_5_12

theorem proposition_5_5_13 (f : ℝ[X]) (h : 3 ≤ f.natDegree) : ¬ Irreducible f :=
  fun hf => (show ¬ (3 : ℕ) ≤ 2 by decide) (h.trans hf.natDegree_le_two)
abbrev RealDegreeBound := @proposition_5_5_13

theorem p322_l35 {p : ℕ} [Fact p.Prime] (h : p % 4 = 1) : ∃ a b : ℕ, a ^ 2 + b ^ 2 = p :=
  Nat.Prime.sq_add_sq (by rw [h]; decide)
abbrev TwoSquaresExistence := @p322_l35

end Aluffi.AlgebraChapter0.Chapter05
