import Tao.Analysis2.Chapter05.PeriodicNorm

/-! Lemma 5.2.7 and Exercise 5.2.2 (PDF 111–112).
Apply positivity to the prescribed linear combination, first
showing its inner product with the second function is zero.
Use the resulting Schwarz bound for the cross term of a sum. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open scoped ComplexConjugate

variable {f g h : ℝ → ℂ}

theorem scalePeriodic (c : ℂ) (hf : ContinuousPeriodic f) :
    ContinuousPeriodic (fun x => c * f x) := (lemma_5_1_5_b hf hf c).2.2.2

theorem subPeriodic (hf : ContinuousPeriodic f) (hg : ContinuousPeriodic g) :
    ContinuousPeriodic (f-g) := (lemma_5_1_5_b hf hg 0).2.1

theorem innerSumLeft (hf : ContinuousPeriodic f) (hg : ContinuousPeriodic g)
    (hh : ContinuousPeriodic h) :
    PeriodicInner (f+g) h = PeriodicInner f h + PeriodicInner g h :=
  (extendedInnerLinear hf hg hh 0).1

theorem innerSumRight (hf : ContinuousPeriodic f) (hg : ContinuousPeriodic g)
    (hh : ContinuousPeriodic h) :
    PeriodicInner f (g+h) = PeriodicInner f g + PeriodicInner f h :=
  (extendedInnerAntilinear hf hg hh 0).1

theorem innerScaleLeft (hf : ContinuousPeriodic f) (hg : ContinuousPeriodic g) (c : ℂ) :
    PeriodicInner (fun t => c * f t) g = c * PeriodicInner f g :=
  (extendedInnerLinear hf hg hg c).2

theorem innerScaleRight (hf : ContinuousPeriodic f) (hg : ContinuousPeriodic g) (c : ℂ) :
    PeriodicInner f (fun t => c * g t) = conj c * PeriodicInner f g :=
  (extendedInnerAntilinear hf hg hg c).2

theorem extendedNormDefinite (periodic : ContinuousPeriodic f) :
    PeriodicNorm f = 0 ↔ f = 0 := by
  rw [periodicNormExtension ⟨f, periodic⟩]
  exact lemma_5_2_7_a periodic

theorem extendedResidualPositivity (first : ContinuousPeriodic f) (second : ContinuousPeriodic g) :
    0 ≤ PeriodicNorm g ^ 2 *
      (PeriodicNorm g ^ 2 * PeriodicNorm f ^ 2 - ‖PeriodicInner f g‖ ^ 2) := by
  rw [periodicNormExtension ⟨f, first⟩, periodicNormExtension ⟨g, second⟩,
    periodicInnerExtension ⟨f, first⟩ ⟨g, second⟩]
  exact exercise_5_2_2_hint first second

theorem extendedCauchySchwarz (first : ContinuousPeriodic f) (second : ContinuousPeriodic g) :
    ‖PeriodicInner f g‖ ≤ PeriodicNorm f * PeriodicNorm g := by
  rw [periodicNormExtension ⟨f, first⟩, periodicNormExtension ⟨g, second⟩,
    periodicInnerExtension ⟨f, first⟩ ⟨g, second⟩]
  exact lemma_5_2_7_b first second

theorem periodicSumSquare (first : ContinuousPeriodic f) (second : ContinuousPeriodic g) :
    PeriodicNorm (f + g) ^ 2 =
      PeriodicNorm f ^ 2 + PeriodicNorm g ^ 2 + 2 * (PeriodicInner f g).re := by
  rw [periodicNormExtension ⟨f + g, sumPeriodic first second⟩, periodicNormExtension ⟨f, first⟩,
    periodicNormExtension ⟨g, second⟩, periodicInnerExtension ⟨f, first⟩ ⟨g, second⟩]
  exact continuousSumSquare first second

theorem extendedTriangle (first : ContinuousPeriodic f) (second : ContinuousPeriodic g) :
    PeriodicNorm (f + g) ≤ PeriodicNorm f + PeriodicNorm g := by
  rw [periodicNormExtension ⟨f + g, sumPeriodic first second⟩, periodicNormExtension ⟨f, first⟩,
    periodicNormExtension ⟨g, second⟩]
  exact lemma_5_2_7_c first second

theorem extendedPythagoras (first : ContinuousPeriodic f) (second : ContinuousPeriodic g)
    (orthogonal : PeriodicInner f g = 0) :
    PeriodicNorm (f + g) ^ 2 = PeriodicNorm f ^ 2 + PeriodicNorm g ^ 2 := by
  rw [periodicNormExtension ⟨f + g, sumPeriodic first second⟩, periodicNormExtension ⟨f, first⟩,
    periodicNormExtension ⟨g, second⟩]
  rw [periodicInnerExtension ⟨f, first⟩ ⟨g, second⟩] at orthogonal
  exact lemma_5_2_7_d first second orthogonal

theorem lemma_5_2_7_e (hf : ContinuousPeriodic f) (c : ℂ) :
    PeriodicNorm (fun t => c*f t) = ‖c‖ * PeriodicNorm f := by
  apply (pow_left_inj₀ (extendedNormNonneg _) (mul_nonneg (norm_nonneg c) (extendedNormNonneg _))
    (show (2:ℕ) ≠ 0 by decide)).mp
  apply Complex.ofReal_injective
  rw [← (extendedNormFormula (scalePeriodic c hf)).2.2,innerScaleRight (scalePeriodic c hf) hf,
    innerScaleLeft hf hf,(extendedNormFormula hf).2.2,mul_pow,Complex.ofReal_mul,Complex.sq_norm,
    Complex.normSq_eq_conj_mul_self,mul_assoc]

abbrev PeriodicHomogeneous := @lemma_5_2_7_e

abbrev exercise_5_2_2 := And.intro (@extendedNormDefinite) (And.intro (@extendedCauchySchwarz)
  (And.intro (@extendedTriangle) (And.intro (@extendedPythagoras) (@lemma_5_2_7_e))))
abbrev VerifyPeriodicNormLaws := exercise_5_2_2

end

end Tao.Analysis2.Chapter05
