import Tao.Analysis2.Chapter05.RootMeanSquare

/-! Exercise 5.2.2 (PDF 112). Start with the self inner product
of the suggested residual. Its inner product with g vanishes. -/

namespace Tao.Analysis2.Chapter05

open scoped ComplexConjugate

variable {f g : ℝ → ℂ}

theorem exercise_5_2_2_hint (first : ContinuousPeriodic f) (second : ContinuousPeriodic g) :
    0 ≤ ContinuousPeriodicNorm ⟨g, second⟩ ^ 2 *
      (ContinuousPeriodicNorm ⟨g, second⟩ ^ 2 * ContinuousPeriodicNorm ⟨f, first⟩ ^ 2 -
        ‖ContinuousPeriodicInner ⟨f, first⟩ ⟨g, second⟩‖ ^ 2) := by
  let coefficient := ContinuousPeriodicInner ⟨f, first⟩ ⟨g, second⟩
  let energy := ContinuousPeriodicNorm ⟨g, second⟩ ^ 2
  let left := fun x => (energy : ℂ) * f x
  let right := fun x => -coefficient * g x
  let residual := left + right
  have leftPeriodic : ContinuousPeriodic left := (lemma_5_1_5_b first first energy).2.2.2
  have rightPeriodic : ContinuousPeriodic right := (lemma_5_1_5_b second second (-coefficient)).2.2.2
  have periodic : ContinuousPeriodic residual := (lemma_5_1_5_b leftPeriodic rightPeriodic 0).1
  have positive := (lemma_5_2_5_b periodic).2.1
  have orthogonal : ContinuousPeriodicInner ⟨residual, periodic⟩ ⟨g, second⟩ = 0 := by
    rw [(lemma_5_2_5_c leftPeriodic rightPeriodic second 0).1,
      (lemma_5_2_5_c first second second energy).2,
      (lemma_5_2_5_c second second second (-coefficient)).2, (p111_l33 second).2.2]
    unfold coefficient energy
    ring
  have pairing : ContinuousPeriodicInner ⟨residual, periodic⟩ ⟨f, first⟩ =
      ↑(energy * ContinuousPeriodicNorm ⟨f, first⟩ ^ 2 - ‖coefficient‖ ^ 2) := by
    rw [(lemma_5_2_5_c leftPeriodic rightPeriodic first 0).1,
      (lemma_5_2_5_c first first first energy).2,
      (lemma_5_2_5_c second first first (-coefficient)).2, (p111_l33 first).2.2,
      lemma_5_2_5_a first second, Complex.ofReal_sub, Complex.ofReal_mul, Complex.sq_norm,
      Complex.normSq_eq_conj_mul_self]
    unfold coefficient
    ring
  have self : ContinuousPeriodicInner ⟨residual, periodic⟩ ⟨residual, periodic⟩ =
      ↑(energy * (energy * ContinuousPeriodicNorm ⟨f, first⟩ ^ 2 - ‖coefficient‖ ^ 2)) := by
    rw [(lemma_5_2_5_d periodic leftPeriodic rightPeriodic 0).1,
      (lemma_5_2_5_d periodic first first energy).2,
      (lemma_5_2_5_d periodic second second (-coefficient)).2,
      orthogonal, mul_zero, add_zero, pairing, Complex.conj_ofReal, Complex.ofReal_mul]
  rwa [self, Complex.ofReal_re] at positive

abbrev SchwarzResidualPositivity := @exercise_5_2_2_hint

end Tao.Analysis2.Chapter05
