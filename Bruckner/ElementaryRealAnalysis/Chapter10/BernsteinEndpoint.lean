import Mathlib.Analysis.Analytic.Within
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exercise 10.5.6, PDF 645. At a greatest point even a relative
power-series expansion need not exist. Each exponential has nonnegative
Taylor coefficients, so continuing their sum to any positive `y` would
give a finite upper bound for every `exp (n² y - n)`. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter10

open Set Filter FormalMultilinearSeries
open scoped Topology ContDiff

namespace BernsteinEndpoint

private def summand (k n : ℕ) (x : ℝ) :=
  ((n : ℝ) ^ 2) ^ k * Real.exp (-(n : ℝ) + (n : ℝ) ^ 2 * x)

private def jet (k : ℕ) (x : ℝ) := ∑' n, summand k n x

private theorem majorant (k : ℕ) : Summable (fun n => summand k n 0) := by
  simpa only [summand, mul_zero, add_zero, neg_one_mul, pow_mul] using
    Real.summable_pow_mul_exp_neg_nat_mul (2 * k) (r := 1) zero_lt_one

private theorem dominated (k n : ℕ) (x : ℝ) (hx : x ∈ Iic (0 : ℝ)) :
    ‖summand k n x‖ ≤ summand k n 0 := by
  rw [Real.norm_of_nonneg (show 0 ≤ summand k n x by unfold summand; positivity)]
  unfold summand
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_monotone (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (show x ≤ 0 from hx) (sq_nonneg _)))

private theorem jetContinuous (k : ℕ) : ContinuousOn (jet k) (Iic 0) :=
  continuousOn_tsum (f := summand k) (fun n => by unfold summand; fun_prop)
    (majorant k) (dominated k)

private theorem jetDerivLeft (k : ℕ) {x : ℝ} (hx : x < 0) :
    HasDerivAt (jet k) (jet (k + 1) x) x := by
  refine hasDerivAt_tsum_of_isPreconnected (g := summand k) (g' := summand (k + 1))
    (majorant (k + 1)) isOpen_Iio isPreconnected_Iio ?_
    (fun n y hy => dominated _ n y (mem_Iic.mpr (mem_Iio.mp hy).le)) (show x ∈ Iio (0 : ℝ) from hx)
    (.of_norm_bounded (majorant k) (fun n => dominated k n x (mem_Iic.mpr hx.le))) hx
  intro n y _
  have h := (((hasDerivAt_id' y).const_mul ((n : ℝ) ^ 2)).const_add (-(n : ℝ))).exp
  refine (h.const_mul (((n : ℝ) ^ 2) ^ k)).congr_deriv ?_
  unfold summand
  rw [pow_succ ((n : ℝ) ^ 2) k]
  ring

private theorem jetDeriv (k : ℕ) {x : ℝ} (hx : x ∈ Iic (0 : ℝ)) :
    HasDerivWithinAt (jet k) (jet (k + 1) x) (Iic 0) x := by
  rcases (show x ≤ 0 from hx).lt_or_eq with h | rfl
  · exact (jetDerivLeft k h).hasDerivWithinAt
  refine hasDerivWithinAt_Iic_of_tendsto_deriv (s := Iio 0)
    (fun _ hy => (jetDerivLeft k hy).differentiableAt.differentiableWithinAt)
    ((jetContinuous k 0 self_mem_Iic).mono Iio_subset_Iic_self) self_mem_nhdsWithin ?_
  have ht : Tendsto (jet (k + 1)) (𝓝[<] 0) (𝓝 (jet (k + 1) 0)) :=
    (jetContinuous (k + 1) 0 self_mem_Iic).mono Iio_subset_Iic_self
  exact ht.congr' (by
    filter_upwards [self_mem_nhdsWithin] with y hy using (jetDerivLeft k hy).deriv.symm)

private theorem jetFormula (k : ℕ) :
    EqOn (iteratedDerivWithin k (jet 0) (Iic 0)) (jet k) (Iic 0) := by
  induction k with
  | zero => simp [EqOn]
  | succ k ih =>
    intro x hx
    rw [iteratedDerivWithin_succ, derivWithin_congr ih (ih hx)]
    exact (jetDeriv k hx).derivWithin (uniqueDiffOn_Iic 0 x hx)

private theorem noExtension : ¬ AnalyticWithinAt ℝ (jet 0) (Iic 0) 0 := by
  intro ha
  obtain ⟨g, _, he, hg⟩ := ha.exists_analyticAt
  rw [insert_eq_of_mem (self_mem_Iic : (0 : ℝ) ∈ Iic 0)] at he
  have hd (k : ℕ) : iteratedDeriv k g 0 = jet k 0 := by
    rw [← iteratedDerivWithin_eq_iteratedDeriv (n := k) (uniqueDiffOn_Iic 0)
      hg.contDiffAt self_mem_Iic,
      ← iteratedDerivWithin_congr (n := k) he self_mem_Iic, jetFormula k self_mem_Iic]
  have ht : ∀ᶠ y in 𝓝 (0 : ℝ), HasSum (fun k : ℕ =>
      jet k 0 / (k.factorial : ℝ) * y ^ k) (g y) := by
    simpa only [ofScalars_apply_eq, smul_eq_mul, zero_add, hd] using
      hg.hasFPowerSeriesAt.eventually_hasSum
  obtain ⟨y, hs, hy⟩ := ((ht.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    eventually_mem_nhdsWithin).exists
  have hy' : 0 < y := hy
  have hb (n : ℕ) : Real.exp (-(n : ℝ) + (n : ℝ) ^ 2 * y) ≤ g y := by
    have hsum : HasSum (fun k : ℕ => Real.exp (-(n : ℝ)) *
        (((n : ℝ) ^ 2 * y) ^ k / (k.factorial : ℝ)))
        (Real.exp (-(n : ℝ) + (n : ℝ) ^ 2 * y)) := by
      rw [Real.exp_add, congrFun Real.exp_eq_exp_ℝ ((n : ℝ) ^ 2 * y)]
      exact (NormedSpace.expSeries_div_hasSum_exp ((n : ℝ) ^ 2 * y)).mul_left (Real.exp (-(n : ℝ)))
    refine hasSum_le (fun k => ?_) hsum hs
    have hterm : summand k n 0 ≤ jet k 0 :=
      (majorant k).le_tsum n (fun i _ => by unfold summand; positivity)
    calc
      _ = summand k n 0 / (k.factorial : ℝ) * y ^ k := by
        simp only [summand, mul_zero, add_zero, mul_pow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hterm
        (Nat.cast_nonneg _)) (pow_nonneg hy'.le _)
  obtain ⟨n, hn⟩ := exists_nat_gt (max (2 / y) (g y))
  obtain ⟨hn₁, hn₂⟩ := max_lt_iff.mp hn
  have hny := (div_lt_iff₀ hy').mp hn₁
  have hlarge := mul_le_mul_of_nonneg_left hny.le (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  nlinarith only [hlarge, hn₂, hb n, Real.add_one_le_exp (-(n : ℝ) + (n : ℝ) ^ 2 * y)]

end BernsteinEndpoint

open BernsteinEndpoint

theorem exercise_10_5_6_right :
    ∃ f : ℝ → ℝ, ContDiffOn ℝ ∞ f (Iic 0) ∧
      (∀ k : ℕ, ∀ y ∈ Iic (0 : ℝ), 0 ≤ iteratedDerivWithin k f (Iic 0) y) ∧
      ¬ AnalyticWithinAt ℝ f (Iic 0) 0 := by
  refine ⟨jet 0, contDiffOn_infty.mpr fun n => ?_, ?_, noExtension⟩
  · apply (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv (uniqueDiffOn_Iic 0)).mpr
    refine ⟨fun k _ => (jetContinuous k).congr (jetFormula k), fun k _ x hx => ?_⟩
    exact ((jetDeriv k hx).congr_of_mem (fun _ hy => jetFormula k hy) hx).differentiableWithinAt
  · intro k y hy
    rw [jetFormula k hy]
    exact tsum_nonneg fun n => by unfold summand; positivity

abbrev BernsteinRelativeAnalyticityMayFailAtRightEndpoint := exercise_10_5_6_right

end Bruckner.ElementaryRealAnalysis.Chapter10
