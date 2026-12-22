import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

noncomputable section

namespace Lang.IntroductionToDifferentiableManifolds.Chapter08

open MeasureTheory MeasureTheory.Measure Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsAddHaarMeasure μ]
  {s : Set E} {f : E → E} {D : E → E →L[ℝ] E}

abbrev p193_l12 (s : Set E) := μ s = 0
abbrev NullSet := @p193_l12

theorem lemma_1_2 {U : Set E} (h : DifferentiableOn ℝ f U) (hs : s ⊆ U) (hz : μ s = 0) :
    μ (f '' s) = 0 :=
  addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ (h.mono hs) hz
abbrev NullImage := @lemma_1_2

theorem theorem_1_4_equal_dimension (hf : ∀ x ∈ s, HasFDerivWithinAt f (D x) s x) (hz : ∀ x ∈ s, (D x).det = 0) :
    μ (f '' s) = 0 := addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ hf hz
abbrev CriticalImageInOneChart := @theorem_1_4_equal_dimension

theorem corollary_2_3 (A : E →ₗ[ℝ] E) (s : Set E) :
    μ (A '' s) = ENNReal.ofReal |LinearMap.det A| * μ s := μ.addHaar_image_linearMap A s
abbrev LinearVolumeScaling := @corollary_2_3

theorem corollary_2_2 (A : E →ₗ[ℝ] E) (hs : μ s = 1) :
    μ (A '' s) = ENNReal.ofReal |LinearMap.det A| := by
  rw [corollary_2_3 μ A, hs, mul_one]
abbrev UnitVolumeImage := @corollary_2_2

theorem proposition_2_4 (hs : MeasurableSet s) (df : ∀ x ∈ s, HasFDerivWithinAt f (D x) s x)
    (hi : InjOn f s) : μ (f '' s) = ∫⁻ x in s, ENNReal.ofReal |(D x).det| ∂μ :=
  (lintegral_abs_det_fderiv_eq_addHaar_image μ hs df hi).symm
abbrev VolumeAsJacobianIntegral := @proposition_2_4

theorem corollary_2_5 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (hs : MeasurableSet s) (df : ∀ x ∈ s, HasFDerivWithinAt f (D x) s x)
    (hi : InjOn f s) (g : E → F) :
    (∫ y in f '' s, g y ∂μ) = ∫ x in s, |(D x).det| • g (f x) ∂μ :=
  integral_image_eq_integral_abs_det_fderiv_smul μ hs df hi g
abbrev WeightedIntegral := @corollary_2_5

theorem theorem_2_6 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (hs : MeasurableSet s) (df : ∀ x ∈ s, HasFDerivWithinAt f (D x) s x)
    (hi : InjOn f s) {g : E → F} (hg : IntegrableOn g (f '' s) μ) :
    IntegrableOn (fun x => |(D x).det| • g (f x)) s μ ∧
      (∫ y in f '' s, g y ∂μ) = ∫ x in s, |(D x).det| • g (f x) ∂μ :=
  ⟨(integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ hs df hi g).mp hg,
    corollary_2_5 μ hs df hi g⟩
abbrev IntegrableChangeOfVariables := @theorem_2_6

end Lang.IntroductionToDifferentiableManifolds.Chapter08
