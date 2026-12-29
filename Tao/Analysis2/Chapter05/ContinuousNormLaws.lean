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

/-- Lemma 5.2.7(b), PDF 111. The hint on PDF 112 only permits
cancelling the squared norm when the second function is nonzero. -/
theorem lemma_5_2_7_b (first : ContinuousPeriodic f) (second : ContinuousPeriodic g) :
    ‖ContinuousPeriodicInner ⟨f, first⟩ ⟨g, second⟩‖ ≤
      ContinuousPeriodicNorm ⟨f, first⟩ * ContinuousPeriodicNorm ⟨g, second⟩ := by
  rcases (p111_l43 ⟨g, second⟩).eq_or_lt with vanishing | positive
  · obtain rfl := (lemma_5_2_7_a second).mp vanishing.symm
    have pairing : ContinuousPeriodicInner ⟨f, first⟩ ⟨0, second⟩ = 0 := by
      apply (remark_5_2_4 first second).unique
      simp only [Pi.zero_apply, map_zero, mul_zero, ComplexArea, remark_5_2_2,
        Complex.zero_re, Complex.zero_im, Chapter03.ClosedIntervalArea, if_pos zero_le_one]
      exact ⟨Chapter03.RiemannArea.zero zero_le_one, Chapter03.RiemannArea.zero zero_le_one⟩
    rw [pairing, norm_zero, ← vanishing, mul_zero]
  · have difference := nonneg_of_mul_nonneg_right
      (exercise_5_2_2_hint first second) (pow_pos positive 2)
    apply le_of_sq_le_sq _ (mul_nonneg (p111_l43 _) positive.le)
    rw [mul_pow, mul_comm (ContinuousPeriodicNorm ⟨f, first⟩ ^ 2)]
    exact sub_nonneg.mp difference

abbrev PeriodicCauchySchwarz := @lemma_5_2_7_b

theorem sumPeriodic (first : ContinuousPeriodic f) (second : ContinuousPeriodic g) :
    ContinuousPeriodic (f + g) := (lemma_5_1_5_b first second 0).1

/-- Hermitian symmetry makes the two cross terms twice the real
part of the inner product. -/
theorem continuousSumSquare (first : ContinuousPeriodic f) (second : ContinuousPeriodic g) :
    ContinuousPeriodicNorm ⟨f + g, sumPeriodic first second⟩ ^ 2 =
      ContinuousPeriodicNorm ⟨f, first⟩ ^ 2 + ContinuousPeriodicNorm ⟨g, second⟩ ^ 2 +
        2 * (ContinuousPeriodicInner ⟨f, first⟩ ⟨g, second⟩).re := by
  have expansion := congrArg Complex.re
    (lemma_5_2_5_d (sumPeriodic first second) first second 0).1
  rw [(p111_l33 (sumPeriodic first second)).2.2, (lemma_5_2_5_c first second first 0).1,
    (lemma_5_2_5_c first second second 0).1, (p111_l33 first).2.2,
    (p111_l33 second).2.2, lemma_5_2_5_a first second] at expansion
  simp only [Complex.add_re, Complex.ofReal_re, Complex.conj_re] at expansion
  linarith

/-- Lemma 5.2.7(c), PDF 111. Apply Cauchy–Schwarz to the cross
term as suggested in Exercise 5.2.2. -/
theorem lemma_5_2_7_c (first : ContinuousPeriodic f) (second : ContinuousPeriodic g) :
    ContinuousPeriodicNorm ⟨f + g, sumPeriodic first second⟩ ≤
      ContinuousPeriodicNorm ⟨f, first⟩ + ContinuousPeriodicNorm ⟨g, second⟩ := by
  apply le_of_sq_le_sq _ (add_nonneg (p111_l43 _) (p111_l43 _))
  rw [continuousSumSquare first second]
  nlinarith [(Complex.re_le_norm _).trans (lemma_5_2_7_b first second)]

abbrev PeriodicTriangle := @lemma_5_2_7_c

/-- Lemma 5.2.7(d), PDF 112. For orthogonal functions the entire
cross term in the squared norm of the sum vanishes. -/
theorem lemma_5_2_7_d (first : ContinuousPeriodic f) (second : ContinuousPeriodic g)
    (orthogonal : ContinuousPeriodicInner ⟨f, first⟩ ⟨g, second⟩ = 0) :
    ContinuousPeriodicNorm ⟨f + g, sumPeriodic first second⟩ ^ 2 =
      ContinuousPeriodicNorm ⟨f, first⟩ ^ 2 + ContinuousPeriodicNorm ⟨g, second⟩ ^ 2 := by
  rw [continuousSumSquare first second, orthogonal, Complex.zero_re, mul_zero, add_zero]

abbrev PeriodicPythagoras := @lemma_5_2_7_d

theorem scalePeriodic (c : ℂ) (periodic : ContinuousPeriodic f) :
    ContinuousPeriodic (fun x => c * f x) := (lemma_5_1_5_b periodic periodic c).2.2.2

/-- Lemma 5.2.7(e), PDF 112. Scaling the two arguments produces
the scalar times its conjugate, hence its squared modulus. -/
theorem lemma_5_2_7_e (periodic : ContinuousPeriodic f) (c : ℂ) :
    ContinuousPeriodicNorm ⟨fun x => c * f x, scalePeriodic c periodic⟩ =
      ‖c‖ * ContinuousPeriodicNorm ⟨f, periodic⟩ := by
  apply (pow_left_inj₀ (p111_l43 _) (mul_nonneg (norm_nonneg c) (p111_l43 _))
    (show (2 : ℕ) ≠ 0 by decide)).mp
  apply Complex.ofReal_injective
  rw [← (p111_l33 (scalePeriodic c periodic)).2.2,
    (lemma_5_2_5_d (scalePeriodic c periodic) periodic periodic c).2,
    (lemma_5_2_5_c periodic periodic periodic c).2, (p111_l33 periodic).2.2,
    mul_pow, Complex.ofReal_mul, Complex.sq_norm, Complex.normSq_eq_conj_mul_self, mul_assoc]

abbrev PeriodicHomogeneous := @lemma_5_2_7_e

/-- Exercise 5.2.2, PDF 112. Combine the five norm laws on
the space of continuous periodic functions in the printed order. -/
theorem exercise_5_2_2 :
    (∀ {f : ℝ → ℂ} (periodic : ContinuousPeriodic f),
      ContinuousPeriodicNorm ⟨f, periodic⟩ = 0 ↔ f = 0) ∧
    (∀ {f g : ℝ → ℂ} (first : ContinuousPeriodic f) (second : ContinuousPeriodic g),
      ‖ContinuousPeriodicInner ⟨f, first⟩ ⟨g, second⟩‖ ≤
        ContinuousPeriodicNorm ⟨f, first⟩ * ContinuousPeriodicNorm ⟨g, second⟩) ∧
    (∀ {f g : ℝ → ℂ} (first : ContinuousPeriodic f) (second : ContinuousPeriodic g),
      ContinuousPeriodicNorm ⟨f + g, sumPeriodic first second⟩ ≤
        ContinuousPeriodicNorm ⟨f, first⟩ + ContinuousPeriodicNorm ⟨g, second⟩) ∧
    (∀ {f g : ℝ → ℂ} (first : ContinuousPeriodic f) (second : ContinuousPeriodic g),
      ContinuousPeriodicInner ⟨f, first⟩ ⟨g, second⟩ = 0 →
      ContinuousPeriodicNorm ⟨f + g, sumPeriodic first second⟩ ^ 2 =
        ContinuousPeriodicNorm ⟨f, first⟩ ^ 2 + ContinuousPeriodicNorm ⟨g, second⟩ ^ 2) ∧
    (∀ {f : ℝ → ℂ} (periodic : ContinuousPeriodic f) (c : ℂ),
      ContinuousPeriodicNorm ⟨fun x => c * f x, scalePeriodic c periodic⟩ =
        ‖c‖ * ContinuousPeriodicNorm ⟨f, periodic⟩) :=
  ⟨@lemma_5_2_7_a, @lemma_5_2_7_b, @lemma_5_2_7_c, @lemma_5_2_7_d, @lemma_5_2_7_e⟩

abbrev VerifyPeriodicNormLaws := exercise_5_2_2

/-- PDF 112. Orthogonality is defined on the domain of the inner product. -/
def p112_l11 (f g : ContinuousPeriodicFunction) : Prop := ContinuousPeriodicInner f g = 0

abbrev PeriodicOrthogonal := p112_l11

theorem PeriodicOrthogonal.symm {f g : ContinuousPeriodicFunction}
    (orthogonal : PeriodicOrthogonal f g) : PeriodicOrthogonal g f := by
  change ContinuousPeriodicInner g f = 0
  rw [lemma_5_2_5_a f.property g.property, show ContinuousPeriodicInner f g = 0 from orthogonal,
    map_zero]

theorem PeriodicOrthogonal.pythagoras {f g : ContinuousPeriodicFunction}
    (orthogonal : PeriodicOrthogonal f g) :
    ContinuousPeriodicNorm ⟨f.val + g.val, sumPeriodic f.property g.property⟩ ^ 2 =
      ContinuousPeriodicNorm f ^ 2 + ContinuousPeriodicNorm g ^ 2 :=
  lemma_5_2_7_d f.property g.property orthogonal

end Tao.Analysis2.Chapter05
