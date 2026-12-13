import Bruckner.ElementaryRealAnalysis.Chapter09.UniformDerivatives
import Bruckner.ElementaryRealAnalysis.Chapter09.UniformDerivativesLimit
import Bruckner.ElementaryRealAnalysis.Chapter09.UniformTestsSine
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Exercises 9.6.1–2. For the sine series, index zero means frequency one.
The factorial series is handled by shifting finite prefixes, without
identifying the sum with an elementary function. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Set Filter
open scoped Topology

theorem p605_l10 (k : ℕ) (x : ℝ) :
    HasDerivAt (SinePowerTerm 3 k)
      (Real.cos (((k : ℝ) + 1) * x) / ((k : ℝ) + 1) ^ 2) x := by
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  unfold SinePowerTerm example_9_18_terms Chapter03.Advanced.index
  simp only [Real.rpow_ofNat]
  apply ((((hasDerivAt_id' x).const_mul ((k : ℝ) + 1)).sin).div_const
    (((k : ℝ) + 1) ^ 3)).congr_deriv
  rw [mul_one, pow_succ _ 2, mul_div_mul_right _ _ hk]

abbrev DerivativeOfSineOverCubedFrequency := p605_l10

theorem exercise_9_6_1_a :
    UniformLimitOn (SinePowerTerm 3) (fun _ => 0) univ ∧
    UniformLimitOn (fun k x => Real.cos (((k : ℝ) + 1) * x) / ((k : ℝ) + 1) ^ 2)
      (fun _ => 0) univ ∧
    (∀ k x, HasDerivAt (SinePowerTerm 3 k)
      (Real.cos (((k : ℝ) + 1) * x) / ((k : ℝ) + 1) ^ 2) x) ∧
    ∀ x : ℝ, HasDerivAt (fun _ => (0 : ℝ)) 0 x := by
  obtain ⟨_, hg⟩ := exercise_9_3_18
  exact ⟨exercise_9_3_21 (example_9_18 (by norm_num : (1 : ℝ) < 3)).1,
    exercise_9_3_21 hg, p605_l10, fun x => hasDerivAt_const x 0⟩

abbrev SineOverCubesSequenceDifferentiatesToTheZeroLimit := exercise_9_6_1_a

theorem exercise_9_6_1_b :
    ∃ f g, UniformSeriesOn (SinePowerTerm 3) f univ ∧
      UniformSeriesOn (fun k x => Real.cos (((k : ℝ) + 1) * x) / ((k : ℝ) + 1) ^ 2)
        g univ ∧ ∀ x, HasDerivAt f (g x) x := by
  obtain ⟨g, hg⟩ := exercise_9_3_18
  have hf := (example_9_18 (by norm_num : (1 : ℝ) < 3)).1
  refine ⟨_, g, hf, hg, fun x => ?_⟩
  have hs := subset_univ (Icc (x - 1) (x + 1))
  have hx : x - 1 < x := by linarith
  have hx' : x < x + 1 := by linarith
  have hd := corollary_9_35 (F := SinePowerTerm 3) (f := fun t => ∑' k, SinePowerTerm 3 k t)
    (D := fun k t => Real.cos (((k : ℝ) + 1) * t) / ((k : ℝ) + 1) ^ 2)
    (hx.trans hx') (fun k t _ => (p605_l10 k t).hasDerivWithinAt)
    (fun k => ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).div_const _).continuousOn)
    (fun _ ht => hf.tendsto_at (hs ht)) (hg.mono hs) x ⟨hx.le, hx'.le⟩
  exact hd.hasDerivAt (Icc_mem_nhds hx hx')

abbrev SineOverCubesSeriesDifferentiatesToCosineOverSquares := exercise_9_6_1_b

private theorem factorialPrefixDerivative (n : ℕ) (t : ℝ) :
    HasDerivAt (FunctionPartialSum (fun k u => u ^ k / (k.factorial : ℝ)) (n + 1))
      (FunctionPartialSum (fun k u => u ^ k / (k.factorial : ℝ)) n t) t := by
  have h (k : ℕ) : HasDerivAt (fun u => u ^ (k + 1) / ((k + 1).factorial : ℝ))
      (t ^ k / (k.factorial : ℝ)) t := by
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    apply ((hasDerivAt_pow (k + 1) t).div_const ((k + 1).factorial : ℝ)).congr_deriv
    rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, mul_div_mul_left _ _ hk]
  have hs := HasDerivAt.fun_sum (u := Finset.range n)
    (A := fun k (u : ℝ) => u ^ (k + 1) / ((k + 1).factorial : ℝ))
    (A' := fun k => t ^ k / (k.factorial : ℝ)) (fun k _ => h k)
  change HasDerivAt (fun u : ℝ => ∑ k ∈ Finset.range (n + 1), u ^ k / (k.factorial : ℝ))
    (∑ k ∈ Finset.range n, t ^ k / (k.factorial : ℝ)) t
  simpa only [Finset.sum_range_succ', Nat.factorial_zero, pow_zero, Nat.cast_one, div_one]
    using hs.add_const 1

private theorem factorialSeriesDerivative (t : ℝ) :
    HasDerivAt (fun u : ℝ => ∑' k : ℕ, u ^ k / (k.factorial : ℝ))
      (∑' k : ℕ, t ^ k / (k.factorial : ℝ)) t := by
  let r := |t| + 1
  let A := fun (k : ℕ) (u : ℝ) => u ^ k / (k.factorial : ℝ)
  let H := fun u : ℝ => ∑' k, A k u
  have ht : |t| < r := lt_add_one _
  obtain ⟨hl, hr⟩ := abs_lt.mp ht
  have hu : UniformSeriesOn A H (Icc (-r) r) := by
    refine (p577_l36 (F := A) (D := Icc (-r) r) ?_ (Real.summable_pow_div_factorial r)).1
    intro k u hu
    unfold A
    rw [abs_div, abs_pow, abs_of_nonneg (show (0 : ℝ) ≤ (k.factorial : ℝ) by positivity)]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hu) k) (Nat.cast_nonneg _)
  have hp : PointwiseLimitOn (fun n => FunctionPartialSum A (n + 1)) H (Icc (-r) r) :=
    fun _ hx => (hu.tendsto_at hx).comp (tendsto_add_atTop_nat 1)
  have hd := p604_l49 (F := fun n => FunctionPartialSum A (n + 1))
    (D := FunctionPartialSum A) (fun n u _ => (factorialPrefixDerivative n u).hasDerivWithinAt)
    hu hp t ⟨hl.le, hr.le⟩
  exact hd.hasDerivAt (Icc_mem_nhds hl hr)

theorem exercise_9_6_2 :
    ∃ y : ℝ → ℝ, PointwiseSeriesOn (fun k x => x ^ (2 * k) / (k.factorial : ℝ)) y univ ∧
      ∀ x, HasDerivAt y (2 * x * y x) x := by
  let H := fun t : ℝ => ∑' k : ℕ, t ^ k / (k.factorial : ℝ)
  refine ⟨fun x => H (x ^ 2), ?_, ?_⟩
  · intro x _
    simpa only [FunctionPartialSum, p562_l05, H, pow_mul] using
      (Real.summable_pow_div_factorial (x ^ 2)).hasSum.tendsto_sum_nat
  · intro x
    apply ((factorialSeriesDerivative (x ^ 2)).scomp x (hasDerivAt_pow 2 x)).congr_deriv
    norm_num [smul_eq_mul, H]

abbrev EvenFactorialSeriesSolvesTheDifferentialEquation := exercise_9_6_2

end Bruckner.ElementaryRealAnalysis.Chapter09
