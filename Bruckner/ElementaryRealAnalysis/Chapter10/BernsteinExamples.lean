import Bruckner.ElementaryRealAnalysis.Chapter10.Bernstein
import Bruckner.ElementaryRealAnalysis.Chapter10.RadiusExercises
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! §10.5, Exercises 7–8 (PDF 645 / printed 623).
The displayed sums omit zero terms. Uniqueness identifies the coefficients
at every degree, including the omitted powers, with the actual Taylor jet. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter10

open Set Filter FormalMultilinearSeries RadiusExercises
open Chapter03 (OrderedSum PowerSeriesTerms)
open scoped Topology ENNReal

private theorem squareSubstitution (a : ℕ → ℝ) (x s : ℝ) :
    OrderedSum (PowerSeriesTerms (evenSlots a) x) s ↔
      OrderedSum (PowerSeriesTerms a (x ^ 2)) s := by
  rw [evenTerms, evenSum]
  simp only [PowerSeriesTerms, Chapter03.p193_l22, pow_mul]

private theorem maclaurinFromEverywhere {a : ℕ → ℝ} {g : ℝ → ℝ}
    (hs : ∀ x, OrderedSum (PowerSeriesTerms a x) (g x)) :
    AnalyticAt ℝ g 0 ∧ ∀ m : ℕ, iteratedDeriv m g 0 / (m.factorial : ℝ) = a m := by
  have hr : ENNReal.ofReal 1 ≤ SeriesRadius a := by
    simpa only [abs_one] using Chapter03.PowerConverges.le_radius (a := a) (x := 1) ⟨_, hs 1⟩
  have h : HasFPowerSeriesAt g (ofScalars ℝ a) 0 := by
    refine ⟨ENNReal.ofReal 1, hr, ENNReal.ofReal_pos.mpr zero_lt_one, ?_⟩
    intro y hy
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero] at hy
    rw [zero_add]
    exact BernsteinAux.hasSumAt (hs y) (hy.trans_le hr)
  have he := h.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries h
  exact ⟨h.analyticAt, fun m => congrFun (ofScalars_series_injective ℝ ℝ he) m⟩

theorem exercise_10_5_7_a :
    AnalyticAt ℝ (fun x : ℝ => Real.cos (x ^ 2)) 0 ∧
    (∀ m : ℕ, iteratedDeriv m (fun x : ℝ => Real.cos (x ^ 2)) 0 / (m.factorial : ℝ) =
      evenSlots (evenSlots (fun n => (-1 : ℝ) ^ n / ((2 * n).factorial : ℝ))) m) ∧
    ∀ x : ℝ, OrderedSum (fun n : ℕ => (-1 : ℝ) ^ n * x ^ (4 * n) /
      ((2 * n).factorial : ℝ)) (Real.cos (x ^ 2)) := by
  have hs (x : ℝ) : OrderedSum (fun n : ℕ => (-1 : ℝ) ^ n * x ^ (4 * n) /
      ((2 * n).factorial : ℝ)) (Real.cos (x ^ 2)) := by
    have he (n : ℕ) : (x ^ 2) ^ (2 * n) = x ^ (4 * n) := by
      rw [← pow_mul, show 2 * (2 * n) = 4 * n by omega]
    apply HasSum.tendsto_sum_nat
    apply (Real.hasSum_cos (x ^ 2)).congr_fun
    intro n
    rw [he]
  have ha := maclaurinFromEverywhere (g := fun x : ℝ => Real.cos (x ^ 2))
    (a := evenSlots (evenSlots (fun n => (-1 : ℝ) ^ n / ((2 * n).factorial : ℝ)))) (by
      intro x
      rw [squareSubstitution, squareSubstitution]
      have he (n : ℕ) : ((x ^ 2) ^ 2) ^ n = x ^ (4 * n) := by
        rw [← pow_mul (x ^ 2) 2 n, ← pow_mul x 2 (2 * n), show 2 * (2 * n) = 4 * n by omega]
      change OrderedSum (fun n => ((-1 : ℝ) ^ n / ((2 * n).factorial : ℝ)) * ((x ^ 2) ^ 2) ^ n) _
      simpa only [he, div_mul_eq_mul_div] using hs x)
  exact ⟨ha.1, ha.2, hs⟩

abbrev CosineOfSquareMaclaurinSeries := exercise_10_5_7_a

theorem exercise_10_5_7_b :
    AnalyticAt ℝ (fun x : ℝ => Real.exp (-(x ^ 2))) 0 ∧
    (∀ m : ℕ, iteratedDeriv m (fun x : ℝ => Real.exp (-(x ^ 2))) 0 / (m.factorial : ℝ) =
      evenSlots (fun n => (-1 : ℝ) ^ n / (n.factorial : ℝ)) m) ∧
    ∀ x : ℝ, OrderedSum (fun n : ℕ => (-1 : ℝ) ^ n * x ^ (2 * n) /
      (n.factorial : ℝ)) (Real.exp (-(x ^ 2))) := by
  have hs (x : ℝ) : OrderedSum (fun n : ℕ => (-1 : ℝ) ^ n * x ^ (2 * n) /
      (n.factorial : ℝ)) (Real.exp (-(x ^ 2))) := by
    rw [Real.exp_eq_exp_ℝ]
    apply HasSum.tendsto_sum_nat
    apply (NormedSpace.expSeries_div_hasSum_exp (-(x ^ 2))).congr_fun
    intro n
    rw [show -(x ^ 2) = (-1 : ℝ) * x ^ 2 by ring, mul_pow, pow_mul]
  have ha := maclaurinFromEverywhere (g := fun x : ℝ => Real.exp (-(x ^ 2)))
    (a := evenSlots (fun n => (-1 : ℝ) ^ n / (n.factorial : ℝ))) (by
      intro x
      rw [squareSubstitution]
      change OrderedSum (fun n => ((-1 : ℝ) ^ n / (n.factorial : ℝ)) * (x ^ 2) ^ n) _
      simpa only [pow_mul, div_mul_eq_mul_div] using hs x)
  exact ⟨ha.1, ha.2, hs⟩

abbrev ExponentialOfNegativeSquareMaclaurinSeries := exercise_10_5_7_b

theorem exercise_10_5_8 {f g : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ c ∈ Ioo a b, AnalyticAt ℝ f c) (hg : ∀ c ∈ Ioo a b, AnalyticAt ℝ g c)
    (α β : ℝ) : ∀ c ∈ Ioo a b, AnalyticAt ℝ (fun x => α * f x + β * g x) c := by
  intro c hc
  exact ((analyticAt_const (v := α)).mul (hf c hc)).add
    ((analyticAt_const (v := β)).mul (hg c hc))

abbrev AnalyticLinearCombinationsOnOpenInterval := @exercise_10_5_8

end Bruckner.ElementaryRealAnalysis.Chapter10
