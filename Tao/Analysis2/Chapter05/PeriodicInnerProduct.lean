import Tao.Analysis2.Chapter05.ComplexIntegration

/-! Lemma 5.2.5 and Exercise 5.2.1 (PDF 111–112).
Positivity is strict for a nonzero function because continuity keeps
the squared norm positive near a nonzero value in the unit interval. -/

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

theorem lemma_5_2_5_d (hf : ContinuousPeriodic f) (hg : ContinuousPeriodic g)
    (hh : ContinuousPeriodic h) (c : ℂ) :
    PeriodicInner f (g+h) = PeriodicInner f g + PeriodicInner f h ∧
    PeriodicInner f (fun t => c*g t) = conj c * PeriodicInner f g := by
  constructor
  · rw [extendedInnerHermitian (lemma_5_1_5_b hg hh 0).1 hf,
      (extendedInnerLinear hg hh hf c).1,map_add,← extendedInnerHermitian hg hf,← extendedInnerHermitian hh hf]
  · rw [extendedInnerHermitian (lemma_5_1_5_b hg hg c).2.2.2 hf,
      (extendedInnerLinear hg hf hf c).2,map_mul,← extendedInnerHermitian hg hf]

abbrev PeriodicAntilinearSecond := @lemma_5_2_5_d

abbrev exercise_5_2_1 := And.intro (@extendedInnerHermitian)
  (And.intro (@extendedInnerPositive) (And.intro (@extendedInnerLinear) (@lemma_5_2_5_d)))
abbrev VerifyPeriodicInnerProduct := exercise_5_2_1

end

end Tao.Analysis2.Chapter05
