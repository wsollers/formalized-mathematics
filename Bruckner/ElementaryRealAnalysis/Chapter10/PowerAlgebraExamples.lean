import Bruckner.ElementaryRealAnalysis.Chapter10.PowerAlgebra
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.NormNum

/-! Example 10.31 and Exercises 10.6.3–5. Use a coefficient at every degree,
including the missing powers of the two trigonometric series. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter10

open Set Filter
open Chapter03 (FormalProduct OrderedSum)
open scoped Topology Real

namespace PowerAlgebra

def exponential (k : ℕ) : ℝ := 1 / (k.factorial : ℝ)

def sine (k : ℕ) : ℝ :=
  if k % 2 = 1 then (-1 : ℝ) ^ (k / 2) / (k.factorial : ℝ) else 0

def cosine (k : ℕ) : ℝ :=
  if k % 2 = 0 then (-1 : ℝ) ^ (k / 2) / (k.factorial : ℝ) else 0

theorem exponentialSeries (D : Set ℝ) : RepresentsOn exponential 0 Real.exp D := by
  refine zeroSeries.mpr fun x _ => ?_
  rw [Real.exp_eq_exp_ℝ]
  simpa only [exponential, div_eq_mul_inv, one_mul, mul_one, mul_comm] using
    (NormedSpace.expSeries_div_hasSum_exp x).tendsto_sum_nat

theorem sineSeries (D : Set ℝ) : RepresentsOn sine 0 Real.sin D := by
  refine zeroSeries.mpr fun x _ => ?_
  have hs : HasSum (fun k => sine k * x ^ k) (0 + Real.sin x) := by
    refine HasSum.even_add_odd ?_ ?_
    · have h (k : ℕ) : (2 * k) % 2 ≠ 1 := by omega
      simp [sine, h, hasSum_zero]
    · apply (Real.hasSum_sin x).congr_fun
      intro k
      rw [sine, if_pos (show (2 * k + 1) % 2 = 1 by omega),
        show (2 * k + 1) / 2 = k by omega, div_mul_eq_mul_div₀]
  rw [zero_add] at hs
  exact hs.tendsto_sum_nat

theorem cosineSeries (D : Set ℝ) : RepresentsOn cosine 0 Real.cos D := by
  refine zeroSeries.mpr fun x _ => ?_
  have hs : HasSum (fun k => cosine k * x ^ k) (Real.cos x + 0) := by
    refine HasSum.even_add_odd ?_ ?_
    · apply (Real.hasSum_cos x).congr_fun
      intro k
      rw [cosine, if_pos (show (2 * k) % 2 = 0 by omega),
        show (2 * k) / 2 = k by omega, div_mul_eq_mul_div₀]
    · have h (k : ℕ) : (2 * k + 1) % 2 ≠ 0 := by omega
      simp [cosine, h, hasSum_zero]
  rw [add_zero] at hs
  exact hs.tendsto_sum_nat

end PowerAlgebra

open PowerAlgebra

theorem p647_l08 :
    RepresentsOn exponential 0 Real.exp univ ∧ exponential 0 = 1 ∧ exponential 1 = 1 ∧
    exponential 2 = 1 / 2 ∧ exponential 3 = 1 / 6 := by
  refine ⟨exponentialSeries _, ?_⟩
  norm_num [exponential, Nat.factorial]

abbrev ExponentialFactorOfSineProduct := p647_l08

theorem example_10_31_corrected (r : ℝ) :
    RepresentsOn (FormalProduct exponential sine) 0 (fun x => Real.exp x * Real.sin x)
      (Ioo (-r) r) ∧
    sine 3 = -(1 / 6) ∧ sine 5 = 1 / 120 ∧
    FormalProduct exponential sine 0 = 0 ∧ FormalProduct exponential sine 1 = 1 ∧
    FormalProduct exponential sine 2 = 1 ∧ FormalProduct exponential sine 3 = 1 / 3 := by
  constructor
  · simpa only [min_self] using
      p645_l31 (exponentialSeries (Ioo (-r) r)) (sineSeries (Ioo (-r) r))
  · norm_num [FormalProduct, Chapter03.definition_3_51, Finset.sum_range_succ,
      exponential, sine, Nat.factorial]

abbrev ExponentialTimesSineByConvolution := example_10_31_corrected

/-- These discrepancies are not repairable by choosing different higher terms. -/
theorem example_10_31_obstruction {r : ℝ} (hr : 0 < r) :
    (∀ a, RepresentsOn a 0 Real.sin (Ioo (-r) r) → a 3 ≠ -(1 / 3) ∧ a 5 ≠ 1 / 5) ∧
    (∀ b, RepresentsOn b 0 (fun x => Real.exp x * Real.sin x) (Ioo (-r) r) → b 3 ≠ 1 / 6) := by
  have h₀ : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_neg_of_pos hr, hr⟩
  obtain ⟨hp, h₃, h₅, _, _, _, hc⟩ := example_10_31_corrected r
  constructor
  · intro a ha
    have he := (coefficients h₀ ha).trans (coefficients h₀ (sineSeries _)).symm
    rw [he, h₃, h₅]
    norm_num
  · intro b hb
    rw [(coefficients h₀ hb).trans (coefficients h₀ hp).symm, hc]
    norm_num

abbrev PrintedSineAndProductCoefficientsImpossible := @example_10_31_obstruction

namespace PowerAlgebra

def quadratic (A B C : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then A else if k = 1 then B else if k = 2 then C else 0

theorem quadraticSeries (A B C : ℝ) (D : Set ℝ) :
    RepresentsOn (quadratic A B C) 0 (fun x => A + B * x + C * x ^ 2) D := by
  refine zeroSeries.mpr fun x _ => ?_
  have h : HasSum (fun k => quadratic A B C k * x ^ k)
      (∑ k ∈ Finset.range 3, quadratic A B C k * x ^ k) := by
    apply hasSum_sum_of_ne_finset_zero
    intro k hk
    rw [Finset.mem_range] at hk
    simp [quadratic, show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega]
  have he : (∑ k ∈ Finset.range 3, quadratic A B C k * x ^ k) = A + B * x + C * x ^ 2 := by
    norm_num [Finset.sum_range_succ, quadratic]
  rw [he] at h
  exact h.tendsto_sum_nat

abbrev rationalCoeffs := LongDivision (quadratic 2 1 0) (quadratic 1 1 1)
abbrev tangentCoeffs := LongDivision sine cosine

end PowerAlgebra

theorem exercise_10_6_3 :
    (∃ δ : ℝ, 0 < δ ∧ RepresentsOn rationalCoeffs 0
      (fun x => (x + 2) / (x ^ 2 + x + 1)) (Ioo (-δ) δ)) ∧
    rationalCoeffs 0 = 2 ∧ rationalCoeffs 1 = -1 ∧ rationalCoeffs 2 = -1 ∧
    rationalCoeffs 3 = 2 ∧ rationalCoeffs 4 = -1 ∧ rationalCoeffs 5 = -1 := by
  constructor
  · have hf : RepresentsOn (quadratic 2 1 0) 0 (fun x => x + 2) (Ioo (-1) 1) := by
      simpa only [one_mul, zero_mul, add_zero, zero_add, add_comm] using
        quadraticSeries 2 1 0 (Ioo (-1) 1)
    have hg : RepresentsOn (quadratic 1 1 1) 0 (fun x => x ^ 2 + x + 1) (Ioo (-1) 1) := by
      have he : (fun x : ℝ => 1 + 1 * x + 1 * x ^ 2) = fun x => x ^ 2 + x + 1 := by
        funext x; ring
      rw [← he]
      exact quadraticSeries 1 1 1 _
    obtain ⟨δ, hδ, _, _, h⟩ := theorem_10_32 zero_lt_one hf hg (by norm_num [quadratic])
    exact ⟨δ, hδ, h⟩
  · have h (n : ℕ) : rationalCoeffs n =
        (quadratic 2 1 0 n - ∑ j ∈ Finset.range n, rationalCoeffs j * quadratic 1 1 1 (n - j)) /
          quadratic 1 1 1 0 := p648_l10 _ _ n
    have h₀ : rationalCoeffs 0 = 2 := by rw [h 0]; norm_num [quadratic]
    have h₁ : rationalCoeffs 1 = -1 := by
      rw [h 1]; norm_num [Finset.sum_range_succ, quadratic, h₀]
    have h₂ : rationalCoeffs 2 = -1 := by
      rw [h 2]; norm_num [Finset.sum_range_succ, quadratic, h₀, h₁]
    have h₃ : rationalCoeffs 3 = 2 := by
      rw [h 3]; norm_num [Finset.sum_range_succ, quadratic, h₀, h₁, h₂]
    have h₄ : rationalCoeffs 4 = -1 := by
      rw [h 4]; norm_num [Finset.sum_range_succ, quadratic, h₀, h₁, h₂, h₃]
    refine ⟨h₀, h₁, h₂, h₃, h₄, ?_⟩
    rw [h 5]
    norm_num [Finset.sum_range_succ, quadratic, h₀, h₁, h₂, h₃, h₄]

abbrev DivideLinearByCyclotomicQuadratic := exercise_10_6_3

theorem exercise_10_6_3_alternative (k : ℕ) :
    rationalCoeffs k =
      iteratedDeriv k (fun x : ℝ => (x + 2) / (x ^ 2 + x + 1)) 0 / (k.factorial : ℝ) := by
  obtain ⟨δ, hδ, h⟩ := exercise_10_6_3.1
  exact congrFun (coefficients ⟨neg_neg_of_pos hδ, hδ⟩ h) k

abbrev TaylorMethodForRationalQuotient := exercise_10_6_3_alternative

theorem exercise_10_6_4 :
    (∃ δ : ℝ, 0 < δ ∧ (∀ x ∈ Ioo (-δ) δ, Real.cos x ≠ 0) ∧
      RepresentsOn tangentCoeffs 0 Real.tan (Ioo (-δ) δ)) ∧
    tangentCoeffs 0 = 0 ∧ tangentCoeffs 1 = 1 ∧ tangentCoeffs 2 = 0 ∧
    tangentCoeffs 3 = 1 / 3 ∧ tangentCoeffs 4 = 0 ∧ tangentCoeffs 5 = 2 / 15 := by
  constructor
  · obtain ⟨δ, hδ, _, hn, h⟩ := theorem_10_32 (r := 1) zero_lt_one
      (sineSeries _) (cosineSeries _) (by norm_num [cosine, Nat.factorial])
    refine ⟨δ, hδ, fun x hx => (hn x hx).1, ?_⟩
    rw [show Real.tan = fun x => Real.sin x / Real.cos x from funext Real.tan_eq_sin_div_cos]
    exact h
  · have h (n : ℕ) : tangentCoeffs n =
        (sine n - ∑ j ∈ Finset.range n, tangentCoeffs j * cosine (n - j)) / cosine 0 :=
      p648_l10 _ _ n
    have h₀ : tangentCoeffs 0 = 0 := by rw [h 0]; norm_num [sine, cosine, Nat.factorial]
    have h₁ : tangentCoeffs 1 = 1 := by
      rw [h 1]; norm_num [Finset.sum_range_succ, sine, cosine, Nat.factorial, h₀]
    have h₂ : tangentCoeffs 2 = 0 := by
      rw [h 2]; norm_num [Finset.sum_range_succ, sine, cosine, Nat.factorial, h₀, h₁]
    have h₃ : tangentCoeffs 3 = 1 / 3 := by
      rw [h 3]; norm_num [Finset.sum_range_succ, sine, cosine, Nat.factorial, h₀, h₁, h₂]
    have h₄ : tangentCoeffs 4 = 0 := by
      rw [h 4]; norm_num [Finset.sum_range_succ, sine, cosine, Nat.factorial, h₀, h₁, h₂, h₃]
    refine ⟨h₀, h₁, h₂, h₃, h₄, ?_⟩
    rw [h 5]
    norm_num [Finset.sum_range_succ, sine, cosine, Nat.factorial, h₀, h₁, h₂, h₃, h₄]

abbrev TangentByDividingSineByCosine := exercise_10_6_4

theorem exercise_10_6_4_alternative (k : ℕ) :
    tangentCoeffs k = iteratedDeriv k Real.tan 0 / (k.factorial : ℝ) := by
  obtain ⟨δ, hδ, _, h⟩ := exercise_10_6_4.1
  exact congrFun (coefficients ⟨neg_neg_of_pos hδ, hδ⟩ h) k

abbrev TaylorMethodForTangent := exercise_10_6_4_alternative

theorem exercise_10_6_5 :
    Real.sin 0 = 0 ∧ (2 : ℝ) * Real.cos 0 = 2 ∧
    RepresentsOn (fun k => 2 * cosine k) 0 (fun x => 2 * Real.cos x) univ ∧
    (∀ x : ℝ, Real.sin x ≠ 0 → Real.sin (2 * x) / Real.sin x = 2 * Real.cos x) ∧
    RepresentsOn (fun k => 2 * cosine k) 0 (fun x => Real.sin (2 * x) / Real.sin x)
      (Ioo (-π) π \ {0}) := by
  have hs : RepresentsOn (fun k => 2 * cosine k) 0 (fun x => 2 * Real.cos x) univ := by
    refine zeroSeries.mpr fun x hx => ?_
    simpa only [mul_assoc] using Chapter03.theorem_3_9
      (zeroSeries.mp (cosineSeries univ) x hx) 2
  have he (x : ℝ) (hn : Real.sin x ≠ 0) :
      Real.sin (2 * x) / Real.sin x = 2 * Real.cos x := by
    rw [Real.sin_two_mul, mul_right_comm, mul_div_cancel_right₀ _ hn]
  refine ⟨Real.sin_zero, by simp, hs, he, ?_⟩
  intro x hx
  have hn : Real.sin x ≠ 0 := by
    rcases lt_or_gt_of_ne (show x ≠ 0 from hx.2) with h | h
    · exact (Real.sin_neg_of_neg_of_neg_pi_lt h hx.1.1).ne
    · exact (Real.sin_pos_of_pos_of_lt_pi h hx.1.2).ne'
  change OrderedSum (fun k => CenteredTerms (fun j => 2 * cosine j) 0 k x)
    (Real.sin (2 * x) / Real.sin x)
  rw [he x hn]
  exact hs x (mem_univ x)

abbrev RemoveTheSineQuotientSingularity := exercise_10_6_5

/-- Lean's total division returns zero at the hole; this is not the
value of the analytic extension. -/
theorem exercise_10_6_5_obstruction :
    ¬ ∃ r : ℝ, 0 < r ∧ ∃ c, RepresentsOn c 0
      (fun x => Real.sin (2 * x) / Real.sin x) (Ioo (-r) r) := by
  rintro ⟨r, hr, c, hc⟩
  have hq := (germ hr hc).analyticAt.continuousAt.continuousWithinAt (s := Ioi 0)
  have hcos : ContinuousAt (fun x => 2 * Real.cos x) 0 :=
    continuousAt_const.mul Real.continuous_cos.continuousAt
  have he := tendsto_nhds_unique_of_eventuallyEq hq.tendsto
    (hcos.continuousWithinAt (s := Ioi 0)).tendsto (by
      filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with x hx
      exact exercise_10_6_5.2.2.2.1 x (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne')
  norm_num at he

abbrev NoSeriesForZeroFilledSineQuotient := exercise_10_6_5_obstruction

end Bruckner.ElementaryRealAnalysis.Chapter10
