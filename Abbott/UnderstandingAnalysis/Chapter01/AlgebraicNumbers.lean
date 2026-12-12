import Abbott.UnderstandingAnalysis.Chapter01.Cardinality
import Mathlib.Algebra.AlgebraicCard
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

namespace Abbott.UnderstandingAnalysis.Chapter01
open Polynomial

theorem definition_P044L022 (x : ℝ) : IsAlgebraic ℤ x ↔
    ∃ p : ℤ[X], p ≠ 0 ∧ aeval x p = 0 := Iff.rfl
abbrev AlgebraicMeansIntegerPolynomialRoot := definition_P044L022

theorem definition_P044L026 (x : ℝ) : Transcendental ℤ x ↔ ¬ IsAlgebraic ℤ x := Iff.rfl
abbrev TranscendentalMeansNotAlgebraic := definition_P044L026

theorem IntegralSquareRoot (n : ℕ) : IsIntegral ℤ (Real.sqrt (n : ℝ)) := by
  apply IsIntegral.of_pow (n := 2) (by decide)
  rw [Real.sq_sqrt (by positivity)]
  exact isIntegral_natCast n

theorem exercise_1_5_9_a :
    IsAlgebraic ℤ (Real.sqrt 2) ∧ IsAlgebraic ℤ ((2 : ℝ) ^ (1 / 3 : ℝ)) ∧
    IsAlgebraic ℤ (Real.sqrt 3 + Real.sqrt 2) := by
  refine ⟨(IntegralSquareRoot 2).isAlgebraic, ?_,
    ((IntegralSquareRoot 3).add (IntegralSquareRoot 2)).isAlgebraic⟩
  apply IsAlgebraic.of_pow (n := 3) (by decide)
  have hr : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 2 := by
    simpa using Real.rpow_inv_natCast_pow (show (0 : ℝ) ≤ 2 by norm_num)
      (show (3 : ℕ) ≠ 0 by decide)
  rw [hr]
  exact isAlgebraic_nat 2
abbrev RootAndRadicalSumAlgebraicExamples := exercise_1_5_9_a

def RootsOfIntegerDegree (n : ℕ+) : Set ℝ :=
  {x | ∃ p : ℤ[X], p.natDegree = (n : ℕ) ∧ p ≠ 0 ∧ aeval x p = 0}

theorem exercise_1_5_9_b (n : ℕ+) : AbbottCountable (RootsOfIntegerDegree n) := by
  apply (AbbottCountableBridge _).2
  constructor
  · apply (Algebraic.countable ℤ ℝ).mono
    rintro x ⟨p, _, hp, hx⟩
    exact ⟨p, hp, hx⟩
  · apply Set.Infinite.to_subtype
    apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (k : ℝ)) Nat.cast_injective
    intro k
    refine ⟨(X - C (k : ℤ)) ^ (n : ℕ), ?_, ?_, ?_⟩
    · rw [natDegree_pow, natDegree_X_sub_C, Nat.mul_one]
    · exact pow_ne_zero _ (X_sub_C_ne_zero _)
    · simp [n.ne_zero]
abbrev FixedDegreeIntegerPolynomialRootsCountable := exercise_1_5_9_b

theorem exercise_1_5_9_c :
    AbbottCountable {x : ℝ // IsAlgebraic ℤ x} ∧
    ¬ ({x : ℝ | Transcendental ℤ x} : Set ℝ).Countable := by
  refine ⟨(AbbottCountableBridge _).2 ⟨Algebraic.countable ℤ ℝ,
    (Algebraic.infinite_of_charZero ℤ ℝ).to_subtype⟩, ?_⟩
  intro ht
  have hu := (Algebraic.countable ℤ ℝ).union ht
  have he : {x : ℝ | IsAlgebraic ℤ x} ∪ {x : ℝ | Transcendental ℤ x} = Set.univ := by
    ext x; simp [Transcendental, Classical.em]
  rw [he, Set.countable_univ_iff] at hu
  exact theorem_1_5_6_ii hu
abbrev AlgebraicsCountableAndTranscendentalsUncountable := exercise_1_5_9_c

end Abbott.UnderstandingAnalysis.Chapter01
