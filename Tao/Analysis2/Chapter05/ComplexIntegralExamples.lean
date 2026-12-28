import Tao.Analysis2.Chapter05.ComplexCalculus
import Mathlib.Analysis.Complex.RealDeriv

/-! PDF 110. For the first harmonic conjugate the exponential and divide by the constant
in its derivative. The endpoint cancellation applies to any nonzero
integer frequency. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Set Complex Chapter04
open scoped ComplexConjugate

theorem harmonicConjugate (ν t : ℝ) : conj (harmonic ν t) = harmonic (-ν) t := by
  unfold harmonic imaginaryExp angle
  rw [imaginaryExponentialConjugate,mul_neg,neg_mul,ofReal_neg,mul_neg]

theorem harmonicAtZero (ν : ℝ) : harmonic ν 0 = 1 := by
  simp [harmonic,imaginaryExp,angle,complexExpZero]

theorem harmonicAtOne (n : ℤ) : harmonic n 1 = 1 := by
  simpa [harmonicAtZero] using (example_5_1_4 n).2.2.2 0

def angularFactor (ν : ℝ) : ℂ := I * (2 * (firstSineZero:ℂ) * ν)

theorem harmonicDerivative (ν x : ℝ) :
    HasDerivAt (harmonic ν) (harmonic ν x * angularFactor ν) x := by
  have he : harmonic ν = fun t : ℝ => Complex.exp (angularFactor ν * (t:ℂ)) := by
    funext t
    unfold harmonic imaginaryExp angle angularFactor
    rw [complexExpBridge]
    push_cast
    ring_nf
  rw [he]
  simpa only [ofReal_one,mul_one] using!
    (((hasDerivAt_id' x).ofReal_comp.const_mul (angularFactor ν)).cexp)

/-- Division by the angular factor gives a primitive of any nonzero
integer harmonic. Periodicity makes its endpoint difference zero. -/
theorem harmonicPeriodIntegral {n : ℤ} (nonzero : n ≠ 0) :
    (∫ t in (0 : ℝ)..1, harmonic n t) = 0 := by
  have factor : angularFactor n ≠ 0 := by
    unfold angularFactor
    exact mul_ne_zero I_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (ofReal_ne_zero.mpr p104_l06.1.ne')) (by exact_mod_cast nonzero))
  let P (x : ℝ) := harmonic n x / angularFactor n
  have derivative (x : ℝ) : HasDerivAt P (harmonic n x) x := by
    simpa only [mul_div_cancel_right₀ _ factor] using
      (harmonicDerivative n x).div_const (angularFactor n)
  have primitive : ComplexIntervalPrimitive 0 1 (harmonic n) P := by
    constructor
    · intro x inside
      exact ⟨Chapter03.segmentAccumulation zero_lt_one inside,
        (reCLM.hasFDerivAt.comp_hasDerivAt x (derivative x)).hasDerivWithinAt⟩
    · intro x inside
      exact ⟨Chapter03.segmentAccumulation zero_lt_one inside,
        (imCLM.hasFDerivAt.comp_hasDerivAt x (derivative x)).hasDerivWithinAt⟩
  have area := continuousComplexArea zero_le_one (p109_l17 n).2.2.2
  rw [p110_l36_fundamental zero_le_one area primitive]
  simp only [P, harmonicAtOne, harmonicAtZero, sub_self]

theorem example_5_2_3 :
    ContinuousPeriodicInner ⟨fun _ => 1, p109_l18 1⟩
      ⟨harmonic 1, by simpa using (p109_l17 1).2.2⟩ = 0 := by
  rw [continuousPeriodicInnerValue]
  change (∫ t in (0 : ℝ)..1, 1 * conj (harmonic 1 t)) = 0
  have integrand : (fun t => 1 * conj (harmonic 1 t)) = harmonic ((-1 : ℤ) : ℝ) := by
    funext t
    rw [one_mul, harmonicConjugate]
    norm_num
  rw [integrand]
  exact harmonicPeriodIntegral (by norm_num)

abbrev FirstHarmonicOrthogonalToConstants := example_5_2_3

end

end Tao.Analysis2.Chapter05
