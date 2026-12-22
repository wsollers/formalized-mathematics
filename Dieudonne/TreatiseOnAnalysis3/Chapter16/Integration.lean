import Mathlib.MeasureTheory.Function.Jacobian

noncomputable section
namespace Dieudonne.TreatiseOnAnalysis3.Chapter16
open Set MeasureTheory MeasureTheory.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsAddHaarMeasure μ]

/-- 16.22.1 · Push a measure weighted by the absolute Jacobian onto the image. -/
theorem p178_l28 {s : Set E} (hs : NullMeasurableSet s μ) {f : E → E} {D : E → E →L[ℝ] E}
    (hd : ∀ x ∈ s, HasFDerivWithinAt f (D x) s x) (hi : InjOn f s) :
    Measure.map f ((μ.restrict s).withDensity fun x => ENNReal.ofReal |(D x).det|) =
      μ.restrict (f '' s) := map_withDensity_abs_det_fderiv_eq_addHaar μ hs hd hi
abbrev JacobianPushforward := @p178_l28

/-- 16.22.1 · Integral over the coordinate image by substitution. -/
theorem p178_l34 {f : OpenPartialHomeomorph E E} {D : E → E →L[ℝ] E}
    (hd : ∀ x ∈ f.source, HasFDerivAt f (D x) x) (g : E → ℝ) :
    ∫ x in f.target, g x ∂μ = ∫ x in f.source, |(D x).det| • g (f x) ∂μ :=
  integral_target_eq_integral_abs_det_fderiv_smul μ hd g
abbrev ChangeOfVariables := @p178_l34

/-- 16.23 · A regular value need not have a preimage. -/
def p185_l04 {M N : Type*} (f : M → N) (critical : Set M) := (f '' critical)ᶜ
abbrev RegularValues := @p185_l04

/-- 16.23.1 · Equal-dimensional Euclidean case, with only differentiability on the given set. -/
theorem p185_l11 {s : Set E} {f : E → E} {D : E → E →L[ℝ] E}
    (hd : ∀ x ∈ s, HasFDerivWithinAt f (D x) s x) (hz : ∀ x ∈ s, (D x).det = 0) :
    μ (f '' s) = 0 := addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ hd hz
abbrev EqualDimensionSard := @p185_l11

/-- 16.24.2 · Integral in a fixed positive reference form, after writing the integrand as its scalar multiple. -/
def p190_l19 {M : Type*} [MeasurableSpace M] (ν : Measure M) (g : M → ℝ) (_ : Integrable g ν) : ℝ :=
  ∫ x, g x ∂ν
abbrev IntegralInPositiveFrame := @p190_l19

end Dieudonne.TreatiseOnAnalysis3.Chapter16
