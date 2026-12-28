import Tao.Analysis2.Chapter05.ComplexIntegration

/-! Transfer the four laws of Lemma 5.2.5 to the extended integral
for use in the remaining applications. The exercise itself is proved
on continuous periodic functions in InnerProductLinearity. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Set MeasureTheory
open scoped ComplexConjugate

variable {f g h : ℝ → ℂ}

theorem extendedInnerHermitian (first : ContinuousPeriodic f) (second : ContinuousPeriodic g) :
    PeriodicInner g f = conj (PeriodicInner f g) := by
  rw [periodicInnerExtension ⟨g, second⟩ ⟨f, first⟩, periodicInnerExtension ⟨f, first⟩ ⟨g, second⟩]
  exact lemma_5_2_5_a first second

theorem innerSelfIntegral (hf : Continuous f) :
    PeriodicInner f f = (squareIntegral f : ℂ) := by
  have he (t : ℝ) : f t * conj (f t) = ((‖f t‖^2:ℝ):ℂ) := by
    rw [Complex.sq_norm,Complex.normSq_eq_conj_mul_self,mul_comm]
  rw [periodicInnerBridge hf hf,squareIntegral]
  simp_rw [he]
  exact intervalIntegral.integral_ofReal

theorem squareIntegralNonneg (f : ℝ → ℂ) : 0 ≤ squareIntegral f :=
  intervalIntegral.integral_nonneg_of_forall zero_le_one (fun t => sq_nonneg ‖f t‖)

theorem extendedInnerPositive (periodic : ContinuousPeriodic f) :
    (PeriodicInner f f).im = 0 ∧ 0 ≤ (PeriodicInner f f).re ∧
    (PeriodicInner f f = 0 ↔ f = 0) := by
  rw [periodicInnerExtension ⟨f, periodic⟩ ⟨f, periodic⟩]
  exact lemma_5_2_5_b periodic

theorem extendedInnerLinear (first : ContinuousPeriodic f) (second : ContinuousPeriodic g)
    (third : ContinuousPeriodic h) (c : ℂ) :
    PeriodicInner (f + g) h = PeriodicInner f h + PeriodicInner g h ∧
    PeriodicInner (fun t => c * f t) g = c * PeriodicInner f g := by
  rw [periodicInnerExtension ⟨f + g, (lemma_5_1_5_b first second c).1⟩ ⟨h, third⟩,
    periodicInnerExtension ⟨f, first⟩ ⟨h, third⟩, periodicInnerExtension ⟨g, second⟩ ⟨h, third⟩,
    periodicInnerExtension ⟨fun x => c * f x, (lemma_5_1_5_b first second c).2.2.2⟩ ⟨g, second⟩,
    periodicInnerExtension ⟨f, first⟩ ⟨g, second⟩]
  exact lemma_5_2_5_c first second third c

theorem extendedInnerAntilinear (first : ContinuousPeriodic f) (second : ContinuousPeriodic g)
    (third : ContinuousPeriodic h) (c : ℂ) :
    PeriodicInner f (g + h) = PeriodicInner f g + PeriodicInner f h ∧
    PeriodicInner f (fun t => c * g t) = conj c * PeriodicInner f g := by
  rw [periodicInnerExtension ⟨f, first⟩ ⟨g + h, (lemma_5_1_5_b second third c).1⟩,
    periodicInnerExtension ⟨f, first⟩ ⟨g, second⟩, periodicInnerExtension ⟨f, first⟩ ⟨h, third⟩,
    periodicInnerExtension ⟨f, first⟩ ⟨fun x => c * g x, (lemma_5_1_5_b second first c).2.2.2⟩]
  exact lemma_5_2_5_d first second third c

end

end Tao.Analysis2.Chapter05
