import Bruckner.ElementaryRealAnalysis.Chapter03.PowerTests
import Bruckner.ElementaryRealAnalysis.Chapter10.Fourier
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.Ring

/-! §10.8, Exercise 1. On the unit circle the coefficient norms themselves
are a summable majorant. Project the ordered complex prefixes, doubling
only the constant cosine coefficient to match the book's convention. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter10

open Filter Set Real FormalMultilinearSeries
open scoped ENNReal

theorem exercise_10_8_1 (α : ℕ → ℂ) (hr : 1 < (ofScalars ℂ α).radius) :
    TendstoUniformlyOn
      (TrigPartial (fun k => if k = 0 then 2 * (α 0).re else (α k).re)
        (fun k => -(α k).im))
      (fun t => (∑' k, α k * Complex.exp (t * Complex.I) ^ k).re) atTop univ ∧
    TendstoUniformlyOn
      (TrigPartial (fun k => if k = 0 then 2 * (α 0).im else (α k).im)
        (fun k => (α k).re))
      (fun t => (∑' k, α k * Complex.exp (t * Complex.I) ^ k).im) atTop univ := by
  have hr₁ : (‖(1 : ℂ)‖₊ : ℝ≥0∞) < (ofScalars ℂ α).radius := by simpa using hr
  have hs : Summable (fun k => ‖α k‖) := by
    simpa only [one_pow, mul_one] using ((Chapter03.p193_l45_corrected α 1).1 hr₁).1
  let F (k : ℕ) (t : ℝ) := α k * Complex.exp (t * Complex.I) ^ k
  have h := tendstoUniformlyOn_tsum_nat (f := F) (s := univ) hs (by
    intro k t _
    simp only [F, norm_mul, norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow, mul_one, le_refl])
  have hu : TendstoUniformlyOn (fun (n : ℕ) t => ∑ k ∈ Finset.range (n + 1), F k t)
      (fun t => ∑' k, F k t) atTop univ :=
    fun u hu => (tendsto_add_atTop_nat 1).eventually (h u hu)
  have hz (t : ℝ) : F 0 t = α 0 := by simp [F]
  have he (k : ℕ) (t : ℝ) :
      F k t = α k * Complex.exp (((k : ℝ) * t : ℝ) * Complex.I) := by
    unfold F
    rw [← Complex.exp_nat_mul, ← mul_assoc (k : ℂ), Complex.ofReal_mul, Complex.ofReal_natCast]
  have hrPart (k : ℕ) (t : ℝ) :
      (F k t).re = (α k).re * cos (k * t) + (-(α k).im) * sin (k * t) := by
    rw [he, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      neg_mul, sub_eq_add_neg]
  have hiPart (k : ℕ) (t : ℝ) :
      (F k t).im = (α k).im * cos (k * t) + (α k).re * sin (k * t) := by
    rw [he, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, add_comm]
  have half (x : ℝ) : 2 * x / 2 = x := by ring
  constructor
  · refine (Complex.uniformContinuous_re.comp_tendstoUniformlyOn hu).congr
      (Eventually.of_forall fun n t _ => ?_)
    change (∑ k ∈ Finset.range (n + 1), F k t).re = _
    rw [Finset.sum_range_succ', Complex.add_re, Complex.re_sum, hz, add_comm]
    simp [TrigPartial, p652_l07, hrPart, half]
  · refine (Complex.uniformContinuous_im.comp_tendstoUniformlyOn hu).congr
      (Eventually.of_forall fun n t _ => ?_)
    change (∑ k ∈ Finset.range (n + 1), F k t).im = _
    rw [Finset.sum_range_succ', Complex.add_im, Complex.im_sum, hz, add_comm]
    simp [TrigPartial, p652_l07, hiPart, half]

abbrev UnitCirclePowerSeriesGivesTwoUniformTrigonometricSeries := exercise_10_8_1

end Bruckner.ElementaryRealAnalysis.Chapter10
