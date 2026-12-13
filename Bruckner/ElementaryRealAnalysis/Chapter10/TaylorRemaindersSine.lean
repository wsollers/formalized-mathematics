import Bruckner.ElementaryRealAnalysis.Chapter10.TaylorRemaindersIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Example 10.26 and Exercise 10.5.1. Two separate error arguments
justify the same ordered expansion. The even coefficients vanish, so
the first `2n` Taylor terms give exactly `n` terms in formula (6). -/

namespace Bruckner.ElementaryRealAnalysis.Chapter10

open Filter Set
open Chapter03 (OrderedSum)
open Chapter07 (TaylorPolynomial TaylorRemainder)
open scoped Topology ContDiff

theorem p642_l04 (k : ℕ) :
    iteratedDeriv (2 * k) Real.sin 0 / ((2 * k).factorial : ℝ) = 0 ∧
    iteratedDeriv (2 * k + 1) Real.sin 0 / ((2 * k + 1).factorial : ℝ) =
      (-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ) := by
  rw [Real.iteratedDeriv_even_sin, Real.iteratedDeriv_odd_sin]
  simp

abbrev SineTaylorCoefficientsOfEvenAndOddDegree := p642_l04

theorem p642_l08 (n : ℕ) (x : ℝ) :
    ∃ z, (z ∈ uIoo 0 x ∨ (0 = x ∧ z = 0)) ∧
      TaylorRemainder Real.sin n 0 x =
        iteratedDeriv (n + 1) Real.sin z / ((n + 1).factorial : ℝ) * x ^ (n + 1) := by
  simpa only [sub_zero] using Chapter07.theorem_7_43 (n := n) (f := Real.sin)
    isOpen_univ ordConnected_univ (Chapter07.TaylorAux.ofSmooth Real.contDiff_sin)
    (mem_univ 0) (mem_univ x)

abbrev LagrangeWitnessForTheSineError := p642_l08

theorem p642_l12 (m : ℕ) (z : ℝ) :
    (|iteratedDeriv m Real.sin z| = |Real.sin z| ∨
      |iteratedDeriv m Real.sin z| = |Real.cos z|) ∧ |iteratedDeriv m Real.sin z| ≤ 1 := by
  refine ⟨?_, Real.abs_iteratedDeriv_sin_le_one m z⟩
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
  · left
    rw [Real.iteratedDeriv_even_sin]
    simp [abs_mul, abs_pow]
  · right
    rw [Real.iteratedDeriv_odd_sin]
    simp [abs_mul, abs_pow]

abbrev EverySineDerivativeHasSineOrCosineMagnitude := p642_l12

theorem p642_l13 (n : ℕ) (x : ℝ) :
    |TaylorRemainder Real.sin n 0 x| ≤ |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  obtain ⟨z, _, he⟩ := p642_l08 n x
  rw [he, abs_mul, abs_div, abs_pow, abs_of_nonneg (show (0 : ℝ) ≤ ((n + 1).factorial : ℝ) by positivity), div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (by positivity) (p642_l12 _ z).2) (by positivity)

abbrev SineErrorBoundFromLagrange := p642_l13

theorem p642_l14 (x : ℝ) :
    Tendsto (fun n : ℕ => |x| ^ (n + 1) / ((n + 1).factorial : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n => |TaylorRemainder Real.sin n 0 x|) atTop (𝓝 0) := by
  have ht := p644_l56 1 |x|
  simp only [one_mul] at ht
  exact ⟨ht, squeeze_zero (fun _ => abs_nonneg _) (fun n => p642_l13 n x) ht⟩

abbrev SineErrorAndItsFactorialMajorantTendToZero := p642_l14

private theorem sineSeriesFromError (x : ℝ)
    (h : Tendsto (fun n => TaylorRemainder Real.sin n 0 x) atTop (𝓝 0)) :
    OrderedSum (fun k : ℕ => (-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ) *
      x ^ (2 * k + 1)) (Real.sin x) := by
  have hs := (p640_l38_point Real.sin 0 x).mpr h
  have he (n : ℕ) :
      (∑ j ∈ Finset.range (2 * n), iteratedDeriv j Real.sin 0 /
        (j.factorial : ℝ) * (x - 0) ^ j) =
      ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ) *
        x ^ (2 * k + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, show 2 * n + 2 = 2 * n + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih,
        (p642_l04 n).1, (p642_l04 n).2, zero_mul, add_zero, sub_zero, Finset.sum_range_succ]
  have hsub : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2 * n by omega) tendsto_id
  unfold OrderedSum Chapter03.definition_3_6 at hs ⊢
  simpa only [Function.comp_def, he] using hs.comp hsub

theorem example_10_26 (x : ℝ) :
    OrderedSum (fun k : ℕ => (-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ) *
      x ^ (2 * k + 1)) (Real.sin x) := by
  apply sineSeriesFromError
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact (p642_l14 x).2

abbrev SineMaclaurinExpansionByLagrange := example_10_26

theorem p642_l18 (n : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    |TaylorRemainder Real.sin n 0 x| ≤ 1 / ((n + 1).factorial : ℝ) :=
  (p642_l13 n x).trans (div_le_div_of_nonneg_right (pow_le_one₀ (abs_nonneg x) hx)
    (by positivity))

abbrev SineErrorOnTheClosedUnitInterval := @p642_l18

theorem p642_l20 {x : ℝ} (hx : |x| ≤ 1) :
    TaylorPolynomial Real.sin 4 0 x = x - x ^ 3 / 6 ∧
    |Real.sin x - (x - x ^ 3 / 6)| < 1 / 100 := by
  have hp : TaylorPolynomial Real.sin 4 0 x = x - x ^ 3 / 6 := by
    have ha := (Chapter07.example_7_44 (a := 1) (x := x) (abs_le.mp hx)).1
    rw [← ha, Chapter07.p489_l19, Chapter07.p489_l19, Finset.sum_range_succ,
      Chapter07.p491_l16.2.2.2, Real.sin_zero, zero_div, zero_mul, add_zero]
  refine ⟨hp, ?_⟩
  have he := p642_l18 4 hx
  rw [TaylorRemainder, Chapter07.p490_l29, hp] at he
  exact he.trans_lt (by norm_num [Nat.factorial])

abbrev FiveTaylorSlotsApproximateSineWithinOneHundredth := @p642_l20

theorem p642_l22 (n : ℕ) (x : ℝ) :
    |TaylorRemainder Real.sin n 0 x| ≤ |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  simpa only [sub_zero, one_mul] using p644_l04 (f := Real.sin) (M := 1)
    isOpen_univ ordConnected_univ Real.contDiff_sin.contDiffOn (mem_univ 0) (mem_univ x) n
    (fun z _ => Real.abs_iteratedDeriv_sin_le_one (n + 1) z)

abbrev SineErrorBoundFromTheIntegral := p642_l22

theorem exercise_10_5_1 (x : ℝ) :
    OrderedSum (fun k : ℕ => (-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ) *
      x ^ (2 * k + 1)) (Real.sin x) := by
  apply sineSeriesFromError
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have ht := p644_l56 1 |x|
  simp only [one_mul] at ht
  exact squeeze_zero (fun _ => abs_nonneg _) (fun n => p642_l22 n x) ht

abbrev SineMaclaurinExpansionByIntegration := exercise_10_5_1

end Bruckner.ElementaryRealAnalysis.Chapter10
