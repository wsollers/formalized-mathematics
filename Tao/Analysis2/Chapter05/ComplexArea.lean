import Tao.Analysis2.Chapter05.ContinuousPeriodicInner
import Tao.Analysis2.Chapter03.LogarithmSeries

/-! Remark 5.2.2, PDF 110. Integrate each component on the closed
interval. Existence for the complex function is equivalent to existence
of both real Darboux integrals. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Chapter03 MeasureTheory
open scoped Classical

variable {a b : ℝ} {f : ℝ → ℂ} {z w : ℂ}

def remark_5_2_2 (a b : ℝ) (f : ℝ → ℂ) (z : ℂ) : Prop :=
  ClosedIntervalArea (fun x => (f x).re) a b z.re ∧
  ClosedIntervalArea (fun x => (f x).im) a b z.im

abbrev ComplexArea := remark_5_2_2

theorem complexAreaExists :
    (∃ z, ComplexArea a b f z) ↔
      (∃ s, ClosedIntervalArea (fun x => (f x).re) a b s) ∧
      (∃ t, ClosedIntervalArea (fun x => (f x).im) a b t) := by
  constructor
  · rintro ⟨z, realPart, imaginaryPart⟩
    exact ⟨⟨z.re, realPart⟩, ⟨z.im, imaginaryPart⟩⟩
  · rintro ⟨⟨s, realPart⟩, ⟨t, imaginaryPart⟩⟩
    exact ⟨⟨s, t⟩, realPart, imaginaryPart⟩

theorem ComplexArea.unique (first : ComplexArea a b f z) (second : ComplexArea a b f w) :
    z = w :=
  Complex.ext (first.1.unique second.1) (first.2.unique second.2)

/-- The default outside the domain carries no integrability assertion. -/
def complexDarbouxIntegral (a b : ℝ) (f : ℝ → ℂ) : ℂ :=
  if existsArea : ∃ z, ComplexArea a b f z then existsArea.choose else 0

theorem ComplexArea.value (area : ComplexArea a b f z) : complexDarbouxIntegral a b f = z := by
  have existsArea : ∃ w, ComplexArea a b f w := ⟨z, area⟩
  rw [complexDarbouxIntegral, dif_pos existsArea]
  exact existsArea.choose_spec.unique area

/-- For an empty interval both real areas vanish. -/
theorem complexAreaEmpty (reversed : b < a) : ComplexArea a b f 0 := by
  simp [ComplexArea, remark_5_2_2, ClosedIntervalArea, reversed.not_ge]

theorem continuousComplexArea (ordered : a ≤ b) (continuous : Continuous f) :
    ComplexArea a b f (∫ t in a..b, f t) := by
  have integrable := (intervalIntegrable_iff_integrableOn_Ioc_of_le ordered).mp
    (continuous.intervalIntegrable a b (μ := volume))
  have realPart := continuousComponentArea ordered (Complex.continuous_re.comp continuous)
  have imaginaryPart := continuousComponentArea ordered (Complex.continuous_im.comp continuous)
  rw [intervalIntegral.integral_of_le ordered] at realPart imaginaryPart ⊢
  simp only [ComplexArea, remark_5_2_2, ClosedIntervalArea, if_pos ordered]
  exact ⟨(congrArg (RiemannArea (fun x => (f x).re) a b) (integral_re integrable)).mp realPart,
    (congrArg (RiemannArea (fun x => (f x).im) a b) (integral_im integrable)).mp imaginaryPart⟩

end

end Tao.Analysis2.Chapter05
