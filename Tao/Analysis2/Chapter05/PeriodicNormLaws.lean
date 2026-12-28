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

theorem sumPeriodic (hf : ContinuousPeriodic f) (hg : ContinuousPeriodic g) :
    ContinuousPeriodic (f+g) := (lemma_5_1_5_b hf hg 0).1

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

theorem lemma_5_2_7_a (hf : ContinuousPeriodic f) : PeriodicNorm f = 0 ↔ f = 0 := by
  have h := (extendedInnerPositive hf).2.2
  rwa [(extendedNormFormula hf).2.2,Complex.ofReal_eq_zero,sq_eq_zero_iff] at h

abbrev PeriodicNormDefinite := @lemma_5_2_7_a

theorem exercise_5_2_2_hint (hf : ContinuousPeriodic f) (hg : ContinuousPeriodic g) :
    0 ≤ PeriodicNorm g ^ 2 *
      (PeriodicNorm g ^ 2 * PeriodicNorm f ^ 2 - ‖PeriodicInner f g‖^2) := by
  let A := PeriodicInner f g
  let B := PeriodicNorm g ^ 2
  let U := fun t => (B:ℂ) * f t
  let V := fun t => -A * g t
  let P := U + V
  have hu : ContinuousPeriodic U := scalePeriodic _ hf
  have hv : ContinuousPeriodic V := scalePeriodic _ hg
  have hp : ContinuousPeriodic P := sumPeriodic hu hv
  have hpg : PeriodicInner P g = 0 := by
    rw [innerSumLeft hu hv hg,innerScaleLeft hf hg,innerScaleLeft hg hg,(extendedNormFormula hg).2.2]
    unfold A B
    ring
  have hpf : PeriodicInner P f = ↑(B * PeriodicNorm f ^ 2 - ‖A‖ ^ 2) := by
    rw [innerSumLeft hu hv hf,innerScaleLeft hf hf,innerScaleLeft hg hf,(extendedNormFormula hf).2.2,
      extendedInnerHermitian hf hg,Complex.ofReal_sub,Complex.ofReal_mul,Complex.sq_norm,
      Complex.normSq_eq_conj_mul_self]
    unfold A
    ring
  have hpp : PeriodicInner P P = ↑(B * (B * PeriodicNorm f ^ 2 - ‖A‖ ^ 2)) := by
    rw [innerSumRight hp hu hv,innerScaleRight hp hf,innerScaleRight hp hg,
      hpg,mul_zero,add_zero,hpf,Complex.conj_ofReal,Complex.ofReal_mul]
  have h₀ := (extendedInnerPositive hp).2.1
  rwa [hpp,Complex.ofReal_re] at h₀

abbrev SchwarzResidualPositivity := @exercise_5_2_2_hint

theorem lemma_5_2_7_b (hf : ContinuousPeriodic f) (hg : ContinuousPeriodic g) :
    ‖PeriodicInner f g‖ ≤ PeriodicNorm f * PeriodicNorm g := by
  rcases (extendedNormNonneg g).eq_or_lt with he|h
  · obtain rfl := (lemma_5_2_7_a hg).mp he.symm
    rw [← he,mul_zero,periodicInnerBridge hf.2 hg.2]
    simp
  have h₁ := nonneg_of_mul_nonneg_right (exercise_5_2_2_hint hf hg) (pow_pos h 2)
  apply le_of_sq_le_sq _ (mul_nonneg (extendedNormNonneg _) h.le)
  rw [mul_pow,mul_comm (PeriodicNorm f ^ 2)]
  exact sub_nonneg.mp h₁

abbrev PeriodicCauchySchwarz := @lemma_5_2_7_b

theorem periodicSumSquare (hf : ContinuousPeriodic f) (hg : ContinuousPeriodic g) :
    PeriodicNorm (f+g) ^ 2 =
      PeriodicNorm f ^ 2 + PeriodicNorm g ^ 2 + 2 * (PeriodicInner f g).re := by
  have he := congrArg Complex.re (innerSumRight (sumPeriodic hf hg) hf hg)
  rw [(extendedNormFormula (sumPeriodic hf hg)).2.2,innerSumLeft hf hg hf,innerSumLeft hf hg hg,
    (extendedNormFormula hf).2.2,(extendedNormFormula hg).2.2,extendedInnerHermitian hf hg] at he
  simp only [Complex.add_re,Complex.ofReal_re,Complex.conj_re] at he
  linarith

theorem lemma_5_2_7_c (hf : ContinuousPeriodic f) (hg : ContinuousPeriodic g) :
    PeriodicNorm (f+g) ≤ PeriodicNorm f + PeriodicNorm g := by
  apply le_of_sq_le_sq _ (add_nonneg (extendedNormNonneg _) (extendedNormNonneg _))
  rw [periodicSumSquare hf hg]
  nlinarith [(Complex.re_le_norm _).trans (lemma_5_2_7_b hf hg)]

abbrev PeriodicTriangle := @lemma_5_2_7_c

theorem lemma_5_2_7_d (hf : ContinuousPeriodic f) (hg : ContinuousPeriodic g)
    (h : PeriodicInner f g = 0) :
    PeriodicNorm (f+g) ^ 2 = PeriodicNorm f ^ 2 + PeriodicNorm g ^ 2 := by
  rw [periodicSumSquare hf hg,h,Complex.zero_re,mul_zero,add_zero]

abbrev PeriodicPythagoras := @lemma_5_2_7_d

theorem lemma_5_2_7_e (hf : ContinuousPeriodic f) (c : ℂ) :
    PeriodicNorm (fun t => c*f t) = ‖c‖ * PeriodicNorm f := by
  apply (pow_left_inj₀ (extendedNormNonneg _) (mul_nonneg (norm_nonneg c) (extendedNormNonneg _))
    (show (2:ℕ) ≠ 0 by decide)).mp
  apply Complex.ofReal_injective
  rw [← (extendedNormFormula (scalePeriodic c hf)).2.2,innerScaleRight (scalePeriodic c hf) hf,
    innerScaleLeft hf hf,(extendedNormFormula hf).2.2,mul_pow,Complex.ofReal_mul,Complex.sq_norm,
    Complex.normSq_eq_conj_mul_self,mul_assoc]

abbrev PeriodicHomogeneous := @lemma_5_2_7_e

abbrev exercise_5_2_2 := And.intro (@lemma_5_2_7_a) (And.intro (@lemma_5_2_7_b)
  (And.intro (@lemma_5_2_7_c) (And.intro (@lemma_5_2_7_d) (@lemma_5_2_7_e))))
abbrev VerifyPeriodicNormLaws := exercise_5_2_2

end

end Tao.Analysis2.Chapter05
