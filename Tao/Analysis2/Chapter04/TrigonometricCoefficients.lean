import Tao.Analysis2.Chapter04.TrigonometricRealParts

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

end

end Tao.Analysis2.Chapter04
