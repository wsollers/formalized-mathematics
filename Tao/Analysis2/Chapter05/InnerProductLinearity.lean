import Tao.Analysis2.Chapter05.PositiveSquare

/-! Linearity of the periodic inner product, Lemma 5.2.5(c–d) on PDF 111.
Use the real Darboux sum and scalar rules on both components. -/

namespace Tao.Analysis2.Chapter05

open Chapter03

variable {f g h : ℝ → ℂ} {u v : ℂ}

lemma ComplexArea.add (first : ComplexArea 0 1 f u) (second : ComplexArea 0 1 g v) :
    ComplexArea 0 1 (fun x => f x + g x) (u + v) := by
  simp only [ComplexArea, remark_5_2_2, ClosedIntervalArea, if_pos zero_le_one,
    Complex.add_re, Complex.add_im] at first second ⊢
  exact ⟨first.1.add second.1, first.2.add second.2⟩

lemma ComplexArea.scale (area : ComplexArea 0 1 f u) (c : ℂ) :
    ComplexArea 0 1 (fun x => c * f x) (c * u) := by
  simp only [ComplexArea, remark_5_2_2, ClosedIntervalArea, if_pos zero_le_one,
    Complex.mul_re, Complex.mul_im] at area ⊢
  constructor
  · simpa only [neg_mul, sub_eq_add_neg] using
      (area.1.scale c.re).add (area.2.scale (-c.im))
  · exact (area.2.scale c.re).add (area.1.scale c.im)

theorem lemma_5_2_5_c (first : ContinuousPeriodic f) (second : ContinuousPeriodic g)
    (third : ContinuousPeriodic h) (c : ℂ) :
    ContinuousPeriodicInner ⟨f + g, (lemma_5_1_5_b first second c).1⟩ ⟨h, third⟩ =
      ContinuousPeriodicInner ⟨f, first⟩ ⟨h, third⟩ +
      ContinuousPeriodicInner ⟨g, second⟩ ⟨h, third⟩ ∧
    ContinuousPeriodicInner ⟨fun x => c * f x, (lemma_5_1_5_b first second c).2.2.2⟩ ⟨g, second⟩ =
      c * ContinuousPeriodicInner ⟨f, first⟩ ⟨g, second⟩ := by
  constructor
  · apply (remark_5_2_4 (lemma_5_1_5_b first second c).1 third).unique
    simp only [Pi.add_apply, add_mul]
    exact (remark_5_2_4 first third).add (remark_5_2_4 second third)
  · apply (remark_5_2_4 (lemma_5_1_5_b first second c).2.2.2 second).unique
    simp only [mul_assoc]
    exact (remark_5_2_4 first second).scale c

abbrev PeriodicLinearFirst := @lemma_5_2_5_c

open scoped ComplexConjugate

/-- Swap the arguments, apply linearity, and conjugate back. -/
theorem lemma_5_2_5_d (first : ContinuousPeriodic f) (second : ContinuousPeriodic g)
    (third : ContinuousPeriodic h) (c : ℂ) :
    ContinuousPeriodicInner ⟨f, first⟩ ⟨g + h, (lemma_5_1_5_b second third c).1⟩ =
      ContinuousPeriodicInner ⟨f, first⟩ ⟨g, second⟩ +
      ContinuousPeriodicInner ⟨f, first⟩ ⟨h, third⟩ ∧
    ContinuousPeriodicInner ⟨f, first⟩ ⟨fun x => c * g x, (lemma_5_1_5_b second first c).2.2.2⟩ =
      conj c * ContinuousPeriodicInner ⟨f, first⟩ ⟨g, second⟩ := by
  constructor
  · rw [lemma_5_2_5_a (lemma_5_1_5_b second third c).1 first,
      (lemma_5_2_5_c second third first c).1, map_add,
      ← lemma_5_2_5_a second first, ← lemma_5_2_5_a third first]
  · rw [lemma_5_2_5_a (lemma_5_1_5_b second first c).2.2.2 first,
      (lemma_5_2_5_c second first first c).2, map_mul, ← lemma_5_2_5_a second first]

abbrev PeriodicAntilinearSecond := @lemma_5_2_5_d

/-- Exercise 5.2.1 (PDF 112). All four laws for the Darboux inner
product on continuous periodic functions. In the second law the hint
rules out a nonzero function with zero squared modulus integral. -/
theorem exercise_5_2_1 :
    (∀ {f g : ℝ → ℂ} (first : ContinuousPeriodic f) (second : ContinuousPeriodic g),
      ContinuousPeriodicInner ⟨g, second⟩ ⟨f, first⟩ =
        conj (ContinuousPeriodicInner ⟨f, first⟩ ⟨g, second⟩)) ∧
    (∀ {f : ℝ → ℂ} (first : ContinuousPeriodic f),
      (ContinuousPeriodicInner ⟨f, first⟩ ⟨f, first⟩).im = 0 ∧
      0 ≤ (ContinuousPeriodicInner ⟨f, first⟩ ⟨f, first⟩).re ∧
      (ContinuousPeriodicInner ⟨f, first⟩ ⟨f, first⟩ = 0 ↔ f = 0)) ∧
    (∀ {f g h : ℝ → ℂ} (first : ContinuousPeriodic f) (second : ContinuousPeriodic g)
        (third : ContinuousPeriodic h) (c : ℂ),
      ContinuousPeriodicInner ⟨f + g, (lemma_5_1_5_b first second c).1⟩ ⟨h, third⟩ =
        ContinuousPeriodicInner ⟨f, first⟩ ⟨h, third⟩ +
        ContinuousPeriodicInner ⟨g, second⟩ ⟨h, third⟩ ∧
      ContinuousPeriodicInner ⟨fun x => c * f x, (lemma_5_1_5_b first second c).2.2.2⟩ ⟨g, second⟩ =
        c * ContinuousPeriodicInner ⟨f, first⟩ ⟨g, second⟩) ∧
    (∀ {f g h : ℝ → ℂ} (first : ContinuousPeriodic f) (second : ContinuousPeriodic g)
        (third : ContinuousPeriodic h) (c : ℂ),
      ContinuousPeriodicInner ⟨f, first⟩ ⟨g + h, (lemma_5_1_5_b second third c).1⟩ =
        ContinuousPeriodicInner ⟨f, first⟩ ⟨g, second⟩ +
        ContinuousPeriodicInner ⟨f, first⟩ ⟨h, third⟩ ∧
      ContinuousPeriodicInner ⟨f, first⟩ ⟨fun x => c * g x, (lemma_5_1_5_b second first c).2.2.2⟩ =
        conj c * ContinuousPeriodicInner ⟨f, first⟩ ⟨g, second⟩) :=
  ⟨@lemma_5_2_5_a, @lemma_5_2_5_b, @lemma_5_2_5_c, @lemma_5_2_5_d⟩

abbrev VerifyPeriodicInnerProduct := exercise_5_2_1

end Tao.Analysis2.Chapter05
