import Tao.Analysis2.Chapter05.ContinuousPeriodicInner
import Tao.Analysis2.Chapter04.ExponentialSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Remark 5.2.2 (PDF 110). Integrate the real
and imaginary parts with the Riemann integral of Volume I. For a
continuous integrand compare each answer with the interval integral
by exhibiting its primitive and applying the fundamental theorem. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Set MeasureTheory Chapter04 Tao.Analysis1.Chapter11
open scoped Classical ComplexConjugate

variable {a b : ℝ} {f g : ℝ → ℂ}

def remark_5_2_2 (a b : ℝ) (f : ℝ → ℂ) (z : ℂ) :=
  RI (Icc a b) (fun x => (f x).re) z.re ∧ RI (Icc a b) (fun x => (f x).im) z.im

abbrev ComplexRI := remark_5_2_2

def complexIntegral (a b : ℝ) (f : ℝ → ℂ) : ℂ :=
  if h : ∃ z, ComplexRI a b f z then h.choose else 0

theorem complexIntegralValue {z : ℂ} (h : ComplexRI a b f z) : complexIntegral a b f = z := by
  have he : ∃ z, ComplexRI a b f z := ⟨_,h⟩
  rw [complexIntegral,dif_pos he]
  exact Complex.ext (he.choose_spec.1.unique h.1) (he.choose_spec.2.unique h.2)

theorem p110_l21 {s t : ℝ} (hr : RI (Icc a b) (fun x => (f x).re) s)
    (hi : RI (Icc a b) (fun x => (f x).im) t) :
    complexIntegral a b f = (s:ℂ) + Complex.I * t := by
  apply complexIntegralValue
  simpa [ComplexRI,remark_5_2_2] using And.intro hr hi

abbrev IntegralOfTwoComponents := @p110_l21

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

/-- The extension used for discontinuous examples, including the square wave.
On the space of Definition 5.2.1 it agrees with the two Darboux integrals. -/
def PeriodicInner (f g : ℝ → ℂ) : ℂ :=
  complexIntegral 0 1 (fun t => f t * conj (g t))

theorem periodicInnerExtension (f g : ContinuousPeriodicFunction) :
    PeriodicInner f.val g.val = ContinuousPeriodicInner f g :=
  (complexIntegralBridge zero_le_one (f.property.2.mul g.property.2.star)).trans
    (continuousPeriodicInnerValue f g).symm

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
