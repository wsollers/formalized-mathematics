import Tao.Analysis2.Chapter05.ComplexIntegralExamples
import Tao.Analysis2.Chapter04.ExponentialSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Comparison with the earlier Riemann integral used by the remaining
applications of Remark 5.2.2 (PDF 110). On a continuous integrand,
both formulations evaluate the same primitive in each component. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Set MeasureTheory Chapter04 Tao.Analysis1.Chapter11
open scoped Classical ComplexConjugate

variable {a b : ℝ} {f g : ℝ → ℂ}

def ComplexRI (a b : ℝ) (f : ℝ → ℂ) (z : ℂ) :=
  RI (Icc a b) (fun x => (f x).re) z.re ∧ RI (Icc a b) (fun x => (f x).im) z.im

def complexIntegral (a b : ℝ) (f : ℝ → ℂ) : ℂ :=
  if h : ∃ z, ComplexRI a b f z then h.choose else 0

theorem complexIntegralValue {z : ℂ} (h : ComplexRI a b f z) : complexIntegral a b f = z := by
  have he : ∃ z, ComplexRI a b f z := ⟨_,h⟩
  rw [complexIntegral,dif_pos he]
  exact Complex.ext (he.choose_spec.1.unique h.1) (he.choose_spec.2.unique h.2)

theorem continuousRealIntegral {u : ℝ → ℝ} (h : a ≤ b) (hu : Continuous u) :
    RI (Icc a b) u (∫ t in a..b, u t) := by
  have hp : ∀ x ∈ Icc a b, HasDerivAt (fun y => ∫ t in a..y, u t) (u x) x :=
    fun _ _ => intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable _ _)
      hu.aestronglyMeasurable.stronglyMeasurableAtFilter hu.continuousAt
  simpa using primitiveIntegral h hu.continuousOn hp

theorem continuousComplexIntegral (h : a ≤ b) (hf : Continuous f) :
    ComplexRI a b f (∫ t in a..b, f t) := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le h).mp
    (hf.intervalIntegrable a b (μ := volume))
  have hr := continuousRealIntegral h (Complex.continuous_re.comp hf)
  have hj := continuousRealIntegral h (Complex.continuous_im.comp hf)
  rw [intervalIntegral.integral_of_le h] at hr hj ⊢
  constructor
  · exact (congrArg (RI (Icc a b) (fun x => (f x).re)) (integral_re hi)).mp hr
  · exact (congrArg (RI (Icc a b) (fun x => (f x).im)) (integral_im hi)).mp hj

theorem complexIntegralBridge (h : a ≤ b) (hf : Continuous f) :
    complexIntegral a b f = ∫ t in a..b, f t :=
  complexIntegralValue (continuousComplexIntegral h hf)

theorem complexIntegralAgreement (ordered : a ≤ b) (continuous : Continuous f) :
    complexIntegral a b f = complexDarbouxIntegral a b f :=
  (complexIntegralBridge ordered continuous).trans
    (continuousComplexArea ordered continuous).value.symm

/-- The extension used for discontinuous examples, including the square wave.
On the space of Definition 5.2.1 it agrees with the two Darboux integrals. -/
def PeriodicInner (f g : ℝ → ℂ) : ℂ :=
  complexIntegral 0 1 (fun t => f t * conj (g t))

theorem periodicInnerExtension (f g : ContinuousPeriodicFunction) :
    PeriodicInner f.val g.val = ContinuousPeriodicInner f g :=
  (complexIntegralBridge zero_le_one (f.property.2.mul g.property.2.star)).trans
    (continuousPeriodicInnerValue f g).symm

/-- The general integral used later for Fourier coefficients gives the
same answer as the calculation in Example 5.2.3. -/
theorem harmonicIntegral {n : ℤ} (nonzero : n ≠ 0) : complexIntegral 0 1 (harmonic n) = 0 :=
  (complexIntegralBridge zero_le_one (p109_l17 n).2.2.2).trans (harmonicPeriodIntegral nonzero)

theorem firstHarmonicExtended : PeriodicInner (fun _ => 1) (harmonic 1) = 0 :=
  (periodicInnerExtension ⟨fun _ => 1, p109_l18 1⟩
    ⟨harmonic 1, by simpa using (p109_l17 1).2.2⟩).trans example_5_2_3

theorem remark_5_2_4 (hf : ContinuousPeriodic f) (hg : ContinuousPeriodic g) :
    ComplexRI 0 1 (fun t => f t * conj (g t)) (PeriodicInner f g) := by
  have hc : Continuous (fun t => f t * conj (g t)) := hf.2.mul hg.2.star
  rw [PeriodicInner,complexIntegralBridge zero_le_one hc]
  exact continuousComplexIntegral zero_le_one hc

abbrev InnerProductIntegrable := @remark_5_2_4

theorem periodicInnerBridge (hf : Continuous f) (hg : Continuous g) :
    PeriodicInner f g = ∫ t in (0:ℝ)..1, f t * conj (g t) :=
  complexIntegralBridge zero_le_one (hf.mul hg.star)

end

end Tao.Analysis2.Chapter05
