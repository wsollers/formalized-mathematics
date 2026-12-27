import Tao.Analysis2.Chapter05.ComplexPrimitive
import Tao.Analysis2.Chapter04.ImproperParts

/-! Remark 5.2.2 (PDF 110). Apply integration by parts on the finite
interval to all four pairs of real components. -/

namespace Tao.Analysis2.Chapter05

open Chapter03 Chapter04 Set

variable {a b : ℝ}

/-- The product of an integrable derivative and a continuous primitive
has a Riemann integral, so the finite formula of §4.3 applies. -/
private lemma componentParts {f g F G : ℝ → ℝ} {s t : ℝ} (ordered : a ≤ b)
    (areaF : ClosedIntervalArea f a b s) (areaG : ClosedIntervalArea g a b t)
    (first : IntervalPrimitive a b f F) (second : IntervalPrimitive a b g G) :
    ∃ r, RiemannArea (f * G) a b r ∧
      RiemannArea (F * g) a b (F b * G b - F a * G a - r) := by
  have continuous : ContinuousOn G (Icc a b) := fun x hx => (second x hx).2.continuousWithinAt
  obtain ⟨_, primitiveArea⟩ := continuousIntervalArea continuous
  simp only [ClosedIntervalArea, if_pos ordered] at areaF areaG primitiveArea
  obtain ⟨r, product⟩ := productAreaExists areaF primitiveArea
  exact ⟨r, product, finiteIntegrationByParts (fun x hx => (first x hx).2)
    (fun x hx => (second x hx).2) areaG product⟩

private lemma subtractAreas {f g : ℝ → ℝ} {s t : ℝ}
    (first : RiemannArea f a b s) (second : RiemannArea g a b t) :
    RiemannArea (fun x => f x - g x) a b (s - t) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using first.add (second.scale (-1))

private lemma changeAreaValue {f : ℝ → ℝ} {s t : ℝ} (area : RiemannArea f a b s)
    (equal : s = t) : RiemannArea f a b t := equal ▸ area

theorem p110_l36_parts {f g F G : ℝ → ℂ} {u v : ℂ} (ordered : a ≤ b)
    (areaF : ComplexArea a b f u) (areaG : ComplexArea a b g v)
    (first : ComplexIntervalPrimitive a b f F) (second : ComplexIntervalPrimitive a b g G) :
    ∃ z, ComplexArea a b (f * G) z ∧ ComplexArea a b (F * g) (F b*G b - F a*G a - z) := by
  obtain ⟨r, realReal, otherRealReal⟩ := componentParts ordered areaF.1 areaG.1 first.1 second.1
  obtain ⟨s, imagImag, otherImagImag⟩ := componentParts ordered areaF.2 areaG.2 first.2 second.2
  obtain ⟨t, realImag, otherRealImag⟩ := componentParts ordered areaF.1 areaG.2 first.1 second.2
  obtain ⟨w, imagReal, otherImagReal⟩ := componentParts ordered areaF.2 areaG.1 first.2 second.1
  refine ⟨⟨r - s, t + w⟩, ?_⟩
  simp only [ComplexArea, remark_5_2_2, ClosedIntervalArea, if_pos ordered]
  refine ⟨⟨subtractAreas realReal imagImag, realImag.add imagReal⟩, ?_, ?_⟩
  · apply changeAreaValue (subtractAreas otherRealReal otherImagImag)
    simp only [Complex.sub_re, Complex.mul_re]
    ring
  · apply changeAreaValue (otherRealImag.add otherImagReal)
    simp only [Complex.sub_im, Complex.mul_im]
    ring

abbrev ComplexIntegrationByParts := @p110_l36_parts

end Tao.Analysis2.Chapter05
