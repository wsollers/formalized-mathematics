import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Dimension.ErdosKaplansky
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Tactic

noncomputable section
namespace OSearcoid.MetricSpaces.AppendixB

open Polynomial Module Cardinal
open scoped Cardinal

def example_b_20_10 : ℝ[X] →ₐ[ℝ] (ℝ → ℝ) where
  toFun p x := p.eval x
  map_zero' := by ext; simp
  map_one' := by ext; simp
  map_add' := by intro p q; ext; simp
  map_mul' := by intro p q; ext; simp
  commutes' := by intro r; ext; simp [Polynomial.algebraMap_eq]
abbrev EvaluateRealPolynomial := example_b_20_10

theorem p291_l04 (p : ℝ[X]) (x : ℝ) :
    EvaluateRealPolynomial p x = ∑ i ∈ p.support, p.coeff i * x ^ i :=
  Polynomial.eval_eq_sum
abbrev PolynomialFunctionAsFinitePowerSum := p291_l04

theorem p291_l07 : Function.Injective EvaluateRealPolynomial ∧
    ∃ S : Subalgebra ℝ (ℝ → ℝ), ∀ f, f ∈ S ↔ ∃ p : ℝ[X], ∀ x, p.eval x = f x := by
  refine ⟨fun p q agree => Polynomial.funext (congrFun agree), EvaluateRealPolynomial.range, ?_⟩
  intro f
  exact ⟨fun ⟨p, same⟩ => ⟨p, congrFun same⟩, fun ⟨p, same⟩ => ⟨p, funext same⟩⟩
abbrev PolynomialFunctionsFormAFaithfulSubalgebra := p291_l07

theorem example_b_20_11_degree (p : ℝ[X]) :
    (p = 0 → p.degree = ⊥) ∧
    (p ≠ 0 → p.degree = p.natDegree ∧
      IsGreatest {i | p.coeff i ≠ 0} p.natDegree) := by
  refine ⟨fun zero => by rw [zero, degree_zero], fun nonzero =>
    ⟨degree_eq_natDegree nonzero, ?_, ?_⟩⟩
  · rw [Set.mem_setOf_eq, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr nonzero
  · intro i member
    exact le_of_not_gt fun larger => member (coeff_eq_zero_of_natDegree_lt larger)
abbrev DegreeFromTheLastNonzeroCoefficient := example_b_20_11_degree

theorem example_b_20_11 (n : ℕ) :
    ∀ p : ℝ[X], p ∈ degreeLT ℝ (n + 1) ↔ p.degree ≤ (n : WithBot ℕ) := by
  intro p
  rw [degreeLT_succ_eq_degreeLE, mem_degreeLE]
abbrev BoundedDegreeDefinesALinearSubspace := example_b_20_11

theorem example_b_20_11_counterexample :
    ∀ p ∈ degreeLT ℝ 1, ∀ q ∈ degreeLT ℝ 1, p * q ∈ degreeLT ℝ 1 := by
  intro p first q second
  rw [example_b_20_11 0] at first second ⊢
  have left : p.degree ≤ 0 := by simpa using first
  have right : q.degree ≤ 0 := by simpa using second
  simpa using (degree_mul_le p q).trans (add_le_add left right)
abbrev DegreeZeroPolynomialsAreClosedUnderMultiplication := example_b_20_11_counterexample

-- `positive` added because of Errata OSearcoid-043.
theorem example_b_20_11_corrected (n : ℕ) (positive : 0 < n) :
    ∃ p ∈ degreeLT ℝ (n + 1), p * p ∉ degreeLT ℝ (n + 1) := by
  refine ⟨X ^ n, (example_b_20_11 n _).mpr (degree_X_pow n).le, ?_⟩
  rw [← pow_add, example_b_20_11, degree_X_pow]
  exact (WithBot.coe_lt_coe.mpr (Nat.lt_add_of_pos_right positive)).not_ge
abbrev PositiveDegreeCutoffsFailMultiplicativeClosure := example_b_20_11_corrected

theorem p292_l28 :
    ∃ S : Submodule ℝ (ℝ → ℝ), ∃ coordinates : ℝ[X] ≃ₗ[ℝ] S,
      ∀ p x, (coordinates p).val x = p.eval x :=
  ⟨EvaluateRealPolynomial.toLinearMap.range,
    LinearEquiv.ofInjective EvaluateRealPolynomial.toLinearMap p291_l07.1, fun _ _ => rfl⟩
abbrev PolynomialFunctionsAsALinearSubspace := p292_l28

theorem example_b_21_4_counterexample : ¬Nonempty ((ℕ → ℝ) ≃ₗ[ℝ] ℝ[X]) := by
  rintro ⟨equiv⟩
  have bound : #ℝ ≤ Module.rank ℝ (ℕ → ℝ) :=
    (le_max_right _ _).trans (max_aleph0_card_le_rank_fun_nat ℝ)
  rw [equiv.rank_eq, ← (basisMonomials ℝ).mk_eq_rank'', mk_nat, mk_real] at bound
  exact aleph0_lt_continuum.not_ge bound
abbrev AllRealSequencesCannotBeALinearCopyOfPolynomials := example_b_21_4_counterexample

-- The sequences have finite support because of Errata OSearcoid-044.
theorem example_b_21_4_corrected :
    ∃ e : (ℕ →₀ ℝ) ≃ₗ[ℝ] ℝ[X], ∀ a x, (e a).eval x = ∑ i ∈ a.support, a i * x ^ i := by
  refine ⟨(basisMonomials ℝ).repr.symm, fun a x => ?_⟩
  rw [Basis.repr_symm_apply, Finsupp.linearCombination_apply, Finsupp.sum]
  simp [Polynomial.coe_basisMonomials, monomial_one_right_eq_X_pow, eval_finsetSum, eval_smul]
abbrev FiniteSupportCoefficientsParametrizeRealPolynomials := example_b_21_4_corrected

theorem example_b_21_5 (n : ℕ) :
    ∃ e : degreeLT ℝ (n + 1) ≃ₗ[ℝ] (Fin (n + 1) → ℝ),
      ∀ (p : degreeLT ℝ (n + 1)) (x : ℝ), p.val.eval x = ∑ i, e p i * x ^ (i : ℕ) :=
  ⟨degreeLTEquiv ℝ _, fun p x => eval_eq_sum_degreeLTEquiv p.property x⟩
abbrev BoundedDegreeCoefficientsGiveFiniteCoordinates := example_b_21_5

theorem example_b_22_3 (n : ℕ) :
    finrank ℝ (degreeLT ℝ (n + 1)) = n + 1 ∧
    ∀ i : Fin (n + 1), (degreeLT.basis ℝ _ i).val = X ^ i.val :=
  ⟨(finrank_eq_card_basis (degreeLT.basis ℝ _)).trans (Fintype.card_fin _),
    fun _ => degreeLT.basis_val _⟩
abbrev PowersThroughTheDegreeBoundAreABasis := example_b_22_3

theorem example_b_22_4 :
    ¬FiniteDimensional ℝ ℝ[X] ∧ ∀ n : ℕ, basisMonomials ℝ n = X ^ n := by
  refine ⟨Module.not_finite_of_infinite_basis (basisMonomials ℝ), fun n => ?_⟩
  rw [coe_basisMonomials]
  exact monomial_one_right_eq_X_pow _
abbrev AllPowersGiveAnInfinitePolynomialBasis := example_b_22_4

theorem p294_l21 (n : ℕ) (x : ℝ) :
    ∃ evaluate : degreeLT ℝ (n + 1) →ₗ[ℝ] ℝ, ∀ p, evaluate p = p.val.eval x := by
  exact ⟨(LinearMap.proj x).comp
    (EvaluateRealPolynomial.toLinearMap.comp (degreeLT ℝ (n + 1)).subtype), fun _ => rfl⟩
abbrev EvaluationOnBoundedDegreePolynomialFunctions := p294_l21

end OSearcoid.MetricSpaces.AppendixB
