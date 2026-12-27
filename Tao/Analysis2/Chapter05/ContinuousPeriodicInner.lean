import Tao.Analysis2.Chapter05.PeriodicMetric
import Tao.Analysis2.Chapter04.PowerSeriesIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Definition 5.2.1 (PDF 110). On C(ℝ/ℤ; ℂ) take the two Darboux integrals
of the product with the conjugate of the second argument. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Chapter03 Chapter04 Set MeasureTheory
open scoped ComplexConjugate

abbrev ContinuousPeriodicFunction := {f : ℝ → ℂ // ContinuousPeriodic f}

def definition_5_2_1 (f g : ContinuousPeriodicFunction) : ℂ :=
  ⟨lowerDarboux (fun x => (f.val x * conj (g.val x)).re) 0 1,
   lowerDarboux (fun x => (f.val x * conj (g.val x)).im) 0 1⟩

abbrev ContinuousPeriodicInner := definition_5_2_1

/-- The integral with variable upper endpoint is a primitive. Thus its
endpoint difference gives the Darboux area used in the definition. -/
theorem continuousComponentArea {a b : ℝ} {u : ℝ → ℝ}
    (ordered : a ≤ b) (continuous : Continuous u) :
    RiemannArea u a b (∫ t in a..b, u t) := by
  have slope (x : ℝ) (_ : x ∈ Icc a b) :
      HasDerivAt (fun y => ∫ t in a..y, u t) (u x) x :=
    intervalIntegral.integral_hasDerivAt_right (continuous.intervalIntegrable _ _)
      continuous.aestronglyMeasurable.stronglyMeasurableAtFilter continuous.continuousAt
  simpa using areaByPrimitive ordered continuous.continuousOn slope

private theorem unitDarbouxValue {u : ℝ → ℝ} (continuous : Continuous u) :
    lowerDarboux u 0 1 = ∫ t in (0 : ℝ)..1, u t := by
  have area := continuousComponentArea zero_le_one continuous
  exact (darbouxBounds area.ordered area.bounded).1.unique area.lower

theorem continuousPeriodicInnerValue (f g : ContinuousPeriodicFunction) :
    ContinuousPeriodicInner f g = ∫ t in (0 : ℝ)..1, f.val t * conj (g.val t) := by
  let product := fun t => f.val t * conj (g.val t)
  have continuous : Continuous product := f.property.2.mul g.property.2.star
  have integrable := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (continuous.intervalIntegrable 0 1 (μ := volume))
  have realPart := unitDarbouxValue (Complex.continuous_re.comp continuous)
  have imaginaryPart := unitDarbouxValue (Complex.continuous_im.comp continuous)
  rw [intervalIntegral.integral_of_le zero_le_one] at realPart imaginaryPart ⊢
  exact Complex.ext (realPart.trans (integral_re integrable))
    (imaginaryPart.trans (integral_im integrable))

end

end Tao.Analysis2.Chapter05
