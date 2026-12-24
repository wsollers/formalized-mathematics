import Tao.Analysis2.Chapter05.ComplexCalculus
import Mathlib.Analysis.Complex.RealDeriv

/-! PDF 110. Compute the affine example componentwise. For the
first harmonic conjugate the exponential and divide by the constant
in its derivative. The endpoint cancellation applies to any nonzero
integer frequency. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Set Complex Chapter04 Tao.Analysis1.Chapter11
open scoped ComplexConjugate

theorem p110_l28 :
    complexIntegral 1 2 (fun t => 1 + I * (t:ℂ)) = 1 + I * (3/2) := by
  have h₁ : RI (Icc (1:ℝ) 2) (fun _ => 1) 1 := by
    convert RIcc (show (1:ℝ) ≤ 2 by norm_num) 1 using 1
    norm_num
  have h₂ : RI (Icc (1:ℝ) 2) (fun t => t) (3/2) := by
    have hd (x : ℝ) : HasDerivAt (fun y : ℝ => y^2/2) x x := by
      simpa using ((hasDerivAt_pow 2 x).div_const 2)
    have hh := primitiveIntegral (show (1:ℝ) ≤ 2 by norm_num)
      continuousOn_id (fun x _ => hd x)
    norm_num at hh
    exact hh
  apply complexIntegralValue
  simpa [ComplexRI,remark_5_2_2] using And.intro h₁ h₂

abbrev ComplexAffineIntegral := p110_l28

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
  rw [PeriodicInner,definition_5_2_1,he]
  exact harmonicIntegral (by norm_num)

abbrev FirstHarmonicOrthogonalToConstants := example_5_2_3

end

end Tao.Analysis2.Chapter05
