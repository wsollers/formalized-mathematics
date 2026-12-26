import Tao.Analysis2.Chapter04.TrigonometricRealParts
import Tao.Analysis2.Chapter04.ExponentialSeries

/-! PDF 103. Use coefficients indexed by every degree, including
zero coefficients of the opposite parity, in order to apply Chapter 4
radius, recentering and termwise differentiation theorems. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Complex Set Tao.Analysis1.Chapter07
open scoped ENNReal

def cosineCoefficient (n : ℕ) := (I^n).re / (n.factorial:ℝ)

def sineCoefficient (n : ℕ) := (I^n).im / (n.factorial:ℝ)

theorem trigTerm (x : ℝ) (n : ℕ) :
    (complexExpTerm (I*x) n).re = terms 0 cosineCoefficient x n ∧
    (complexExpTerm (I*x) n).im = terms 0 sineCoefficient x n := by
  have he : complexExpTerm (I*x) n = I^n * ((expTerms x n:ℝ):ℂ) := by
    simp only [complexExpTerm,expTerms,mul_pow,ofReal_div,ofReal_pow,ofReal_natCast]
    ring
  rw [he]
  simp only [mul_re,mul_im,ofReal_re,ofReal_im,mul_zero,zero_add,sub_zero,terms,PowerTerm,
    definition_4_1_1,cosineCoefficient,sineCoefficient,expTerms]
  constructor <;> ring

theorem p103_l12_series (x : ℝ) :
    SumsTo (terms 0 cosineCoefficient x) (Real.cos x) ∧
    SumsTo (terms 0 sineCoefficient x) (Real.sin x) := by
  change NumericalSeriesSumsTo (terms 0 cosineCoefficient x) (Real.cos x) ∧
    NumericalSeriesSumsTo (terms 0 sineCoefficient x) (Real.sin x)
  have h := (p100_l53 _ _).mp (p100_l67 (I*x))
  rw [(theorem_4_7_2_f_parts x).1,(theorem_4_7_2_f_parts x).2]
  exact ⟨by simpa only [(trigTerm x _).1] using h.1,
    by simpa only [(trigTerm x _).2] using h.2⟩

abbrev RealTrigonometricExpansion := p103_l12_series

theorem p103_l12 : Radius cosineCoefficient = ∞ ∧ Radius sineCoefficient = ∞ := by
  exact ⟨p081_l15 0 _ _ (fun x _ => ⟨_,(p103_l12_series x).1⟩) (fun _ h => (not_top_lt h).elim),
    p081_l15 0 _ _ (fun x _ => ⟨_,(p103_l12_series x).2⟩) (fun _ h => (not_top_lt h).elim)⟩

abbrev TrigonometricInfiniteRadius := p103_l12

theorem p103_l13 : RealAnalyticOn univ Real.cos ∧ RealAnalyticOn univ Real.sin := by
  have h (f : ℝ → ℝ) (c : ℕ → ℝ) (hs : ∀ x, SumsTo (terms 0 c x) (f x)) :
      RealAnalyticOn univ f := by
    refine ⟨isOpen_univ,fun x _ => ?_⟩
    have ht : Expansion univ f 0 (|x|+1) c :=
      expansionOfSums (by positivity) (subset_univ _) (fun t _ => hs t)
    exact exercise_4_2_8_f ht (memCentered.mpr (by simp))
  exact ⟨h _ _ (fun x => (p103_l12_series x).1),h _ _ (fun x => (p103_l12_series x).2)⟩

abbrev RealTrigonometricAnalytic := p103_l13

theorem p103_l03_absolute (x : ℝ) :
    Absolute (fun n : ℕ => (-1:ℝ)^n * x^(2*n) / (2*n).factorial) ∧
    Absolute (fun n : ℕ => (-1:ℝ)^n * x^(2*n+1) / (2*n+1).factorial) := by
  have ht := (Tao.Analysis1.Chapter08.AbsoluteSummabilityBridge _).mp (exponentialAbsolute |x|)
  have he := ht.comp_injective (i := fun n => 2*n) (by intro a b h; dsimp at h; omega)
  have ho := ht.comp_injective (i := fun n => 2*n+1) (by intro a b h; dsimp at h; omega)
  constructor
  · refine ⟨_,(he.congr (g := fun n : ℕ =>
      |(-1:ℝ)^n * x^(2*n) / (2*n).factorial|) ?_).hasSum.tendsto_sum_nat⟩
    intro n
    simp [expTerms,abs_div,abs_mul,abs_pow]
  · refine ⟨_,(ho.congr (g := fun n : ℕ =>
      |(-1:ℝ)^n * x^(2*n+1) / (2*n+1).factorial|) ?_).hasSum.tendsto_sum_nat⟩
    intro n
    simp [expTerms,abs_div,abs_mul,abs_pow]

abbrev AbsoluteRealTrigonometricSeries := p103_l03_absolute

end

end Tao.Analysis2.Chapter04
