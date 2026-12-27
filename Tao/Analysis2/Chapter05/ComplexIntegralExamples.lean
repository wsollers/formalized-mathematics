import Tao.Analysis2.Chapter05.ComplexCalculus
import Tao.Analysis2.Chapter05.ComplexIntegration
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

theorem harmonicIntegral {n : ℤ} (hn : n ≠ 0) : complexIntegral 0 1 (harmonic n) = 0 := by
  have h₀ : angularFactor n ≠ 0 := by
    unfold angularFactor
    exact mul_ne_zero I_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (ofReal_ne_zero.mpr p104_l06.1.ne')) (by exact_mod_cast hn))
  have hd (x : ℝ) : HasDerivAt (fun t => harmonic n t / angularFactor n) (harmonic n x) x := by
    simpa only [mul_div_cancel_right₀ _ h₀] using (harmonicDerivative n x).div_const (angularFactor n)
  have hc := (p109_l17 n).2.2.2
  rw [complexIntegralBridge zero_le_one hc,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable _ _),
    harmonicAtOne,harmonicAtZero,sub_self]

theorem example_5_2_3 : PeriodicInner (fun _ => 1) (harmonic 1) = 0 := by
  have he : (fun x => 1 * conj (harmonic 1 x)) = harmonic ((-1:ℤ):ℝ) := by
    funext x
    rw [one_mul,harmonicConjugate]
    norm_num
  rw [PeriodicInner,he]
  exact harmonicIntegral (by norm_num)

abbrev FirstHarmonicOrthogonalToConstants := example_5_2_3

end

end Tao.Analysis2.Chapter05
