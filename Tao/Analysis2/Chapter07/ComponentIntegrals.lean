import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! Introduction to Chapter 7, PDF 158–159. Componentwise reduction
for finite-dimensional vectors and complex numbers, and the integral
of the unit function. The underlying measure can be arbitrary. -/

namespace Tao.Analysis2.Chapter07

noncomputable section

open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem p158_l09 {f : X → ℂ} :
    (Integrable f μ ↔
      Integrable (fun x => (f x).re) μ ∧ Integrable (fun x => (f x).im) μ) ∧
    (Integrable f μ →
      (∫ x, f x ∂μ) = (∫ x, (f x).re ∂μ : ℝ) + (∫ x, (f x).im ∂μ : ℝ) * Complex.I) :=
  ⟨(Integrable.re_im_iff (f := f) (μ := μ)).symm, fun h => (integral_re_add_im h).symm⟩

abbrev ComplexByRealParts := @p158_l09

theorem p158_l11 {n : ℕ} {f : X → Fin n → ℝ} :
    (Integrable f μ ↔ ∀ i, Integrable (fun x => f x i) μ) ∧
    (Integrable f μ → ∀ i, (∫ x, f x ∂μ) i = ∫ x, f x i ∂μ) :=
  ⟨integrable_pi_iff, fun h => eval_integral (f := f) h.eval⟩

abbrev VectorByCoordinates := @p158_l11

theorem p159_l11 (s : Set X) : (∫⁻ _ in s, (1 : ℝ≥0∞) ∂μ) = μ s := by
  rw [lintegral_const,one_mul,Measure.restrict_apply_univ]

abbrev MeasureByUnitIntegral := @p159_l11

end

end Tao.Analysis2.Chapter07
