import Tao.Analysis2.Chapter05.ContinuousPeriodicInner
import Tao.Analysis2.Chapter03.LogarithmSeries
import Tao.Analysis2.Chapter03.PolynomialMoments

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

private theorem sameClosedIntervalArea {u v : ℝ → ℝ} {s : ℝ}
    (area : ClosedIntervalArea u a b s) (agrees : Set.EqOn u v (Set.Icc a b)) :
    ClosedIntervalArea v a b s := by
  by_cases ordered : a ≤ b
  · simp only [ClosedIntervalArea, if_pos ordered] at area ⊢
    exact area.congr agrees
  · simpa only [ClosedIntervalArea, if_neg ordered] using area

/-- In the printed decomposition f = g + ih, only the values on [a,b]
enter the real integrals. The two real areas give a complex area witness. -/
theorem areaOfDecomposition {g h : ℝ → ℝ} {s t : ℝ}
    (decomposition : ∀ x ∈ Set.Icc a b, f x = (g x : ℂ) + Complex.I * h x)
    (realArea : ClosedIntervalArea g a b s) (imaginaryArea : ClosedIntervalArea h a b t) :
    ComplexArea a b f ((s : ℂ) + Complex.I * t) := by
  have realPart : Set.EqOn g (fun x => (f x).re) (Set.Icc a b) := by
    intro x inside
    simp [decomposition x inside]
  have imaginaryPart : Set.EqOn h (fun x => (f x).im) (Set.Icc a b) := by
    intro x inside
    simp [decomposition x inside]
  simpa [ComplexArea, remark_5_2_2] using
    And.intro (sameClosedIntervalArea realArea realPart)
      (sameClosedIntervalArea imaginaryArea imaginaryPart)

theorem p110_l21 {s t : ℝ}
    (realArea : ClosedIntervalArea (fun x => (f x).re) a b s)
    (imaginaryArea : ClosedIntervalArea (fun x => (f x).im) a b t) :
    complexDarbouxIntegral a b f = (s : ℂ) + Complex.I * t := by
  apply ComplexArea.value
  apply areaOfDecomposition _ realArea imaginaryArea
  intro x _
  rw [mul_comm Complex.I, Complex.re_add_im]

abbrev IntegralOfTwoComponents := @p110_l21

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
