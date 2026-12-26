import Tao.Analysis2.Chapter04.TrigonometricRealParts
import Tao.Analysis2.Chapter04.TrigonometricRatios

/-! PDF 102–103. Project the ordered partial sums for exp(ix) onto
the real and imaginary axes. Index both power series by all degrees,
retaining a zero coefficient at each degree of the opposite parity. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Complex

def cosineCoefficient (n : ℕ) := (I^n).re / (n.factorial : ℝ)

def sineCoefficient (n : ℕ) := (I^n).im / (n.factorial : ℝ)

theorem trigTerm (x : ℝ) (n : ℕ) :
    (complexExpTerm (I*x) n).re = terms 0 cosineCoefficient x n ∧
    (complexExpTerm (I*x) n).im = terms 0 sineCoefficient x n := by
  have factor : complexExpTerm (I*x) n = I^n * ((expTerms x n : ℝ) : ℂ) := by
    simp only [complexExpTerm, expTerms, mul_pow, ofReal_div, ofReal_pow, ofReal_natCast]
    ring
  rw [factor]
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, mul_zero, zero_add, sub_zero, terms,
    PowerTerm, definition_4_1_1, cosineCoefficient, sineCoefficient, expTerms]
  constructor <;> ring

theorem p103_l12_series (x : ℝ) :
    NumericalSeriesSumsTo (terms 0 cosineCoefficient x) (Real.cos x) ∧
    NumericalSeriesSumsTo (terms 0 sineCoefficient x) (Real.sin x) := by
  obtain ⟨realLimit, imaginaryLimit⟩ := (p100_l53 _ _).mp (p100_l67 (I*x))
  obtain ⟨cosine, sine⟩ := theorem_4_7_2_f_parts x
  rw [cosine, sine]
  constructor
  · simpa only [(trigTerm x _).1] using realLimit
  · simpa only [(trigTerm x _).2] using imaginaryLimit

abbrev RealTrigonometricExpansion := p103_l12_series

open scoped ENNReal

/-- Insert the missing zero terms into the two series tested on PDF 103.
Absolute convergence permits merging the even and odd subsequences. -/
private lemma trigonometricSummability (x : ℝ) :
    Summable (terms 0 cosineCoefficient x) ∧ Summable (terms 0 sineCoefficient x) := by
  obtain ⟨cosine, sine⟩ := p103_l03_absolute x
  have evenPower (n : ℕ) : I^(2*n) = (((-1 : ℝ)^n : ℝ) : ℂ) := by
    rw [pow_mul, I_sq, ofReal_pow, ofReal_neg, ofReal_one]
  have oddPower (n : ℕ) : I^(2*n+1) = (((-1 : ℝ)^n : ℝ) : ℂ) * I := by
    rw [pow_succ, evenPower]
  constructor
  · apply Summable.even_add_odd
    · apply (summableOfAbsoluteSeries cosine).congr
      intro n
      simp only [terms, PowerTerm, definition_4_1_1, cosineCoefficient, evenPower,
        ofReal_re, sub_zero]
      ring
    · simp only [terms, PowerTerm, definition_4_1_1, cosineCoefficient, oddPower,
        mul_re, I_re, I_im, ofReal_im, mul_zero, zero_mul, sub_zero, zero_div]
      exact summable_zero
  · apply Summable.even_add_odd
    · simp only [terms, PowerTerm, definition_4_1_1, sineCoefficient, evenPower,
        ofReal_im, zero_div, zero_mul]
      exact summable_zero
    · apply (summableOfAbsoluteSeries sine).congr
      intro n
      simp only [terms, PowerTerm, definition_4_1_1, sineCoefficient, oddPower,
        mul_im, I_re, I_im, ofReal_re, mul_one, mul_zero, add_zero, sub_zero]
      ring

/-- A finite radius would contradict convergence at every real argument. -/
theorem p103_l12 : Radius cosineCoefficient = ∞ ∧ Radius sineCoefficient = ∞ := by
  have infinite (c : ℕ → ℝ) (converges : ∀ x : ℝ, Summable (terms 0 c x)) :
      Radius c = ∞ := by
    apply p081_l15 0
    · exact fun x _ => ⟨_, (converges x).hasSum.tendsto_sum_nat⟩
    · exact fun _ outside => (not_top_lt outside).elim
  exact ⟨infinite _ (fun x => (trigonometricSummability x).1),
    infinite _ (fun x => (trigonometricSummability x).2)⟩

abbrev TrigonometricInfiniteRadius := p103_l12

/-- The expansions at zero work on every interval of positive radius. -/
theorem trigonometricExpansionsAtZero {r : ℝ} (positive : 0 < r) :
    Expansion Set.univ Real.cos 0 r cosineCoefficient ∧
    Expansion Set.univ Real.sin 0 r sineCoefficient := by
  obtain ⟨cosineRadius, sineRadius⟩ := p103_l12
  exact ⟨⟨positive, Set.subset_univ _, by rw [cosineRadius]; exact le_top,
      fun x _ => (p103_l12_series x).1⟩,
    ⟨positive, Set.subset_univ _, by rw [sineRadius]; exact le_top,
      fun x _ => (p103_l12_series x).2⟩⟩

end

end Tao.Analysis2.Chapter04
