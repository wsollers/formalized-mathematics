import Tao.Analysis2.Chapter05.InnerProductLinearity

/-! The L² norm on C(ℝ/ℤ; ℂ), PDF 111. Lemma 5.2.5(b) makes the
self inner product real and nonnegative, so take the real square root. -/

namespace Tao.Analysis2.Chapter05

open scoped ComplexConjugate

noncomputable def p111_l20 (f : ContinuousPeriodicFunction) : ℝ :=
  Real.sqrt (ContinuousPeriodicInner f f).re

noncomputable abbrev ContinuousPeriodicNorm := p111_l20

/-- The integral under the square root is real and nonnegative. -/
theorem continuousPeriodicNormIntegral (f : ContinuousPeriodicFunction) :
    let integral := complexDarbouxIntegral 0 1 (fun x => f.val x * conj (f.val x))
    integral.im = 0 ∧ 0 ≤ integral.re ∧ ContinuousPeriodicNorm f = Real.sqrt integral.re := by
  dsimp only
  rw [(remark_5_2_4 f.property f.property).value]
  have positive := lemma_5_2_5_b f.property
  exact ⟨positive.1, positive.2.1, rfl⟩

/-- PDF 111. In the self inner product the integrand is the
squared modulus. Nonnegativity permits squaring the real root. -/
theorem p111_l33 {f : ℝ → ℂ} (periodic : ContinuousPeriodic f) :
    ContinuousPeriodicNorm ⟨f, periodic⟩ = Real.sqrt (∫ t in (0 : ℝ)..1, ‖f t‖ ^ 2) ∧
    ContinuousPeriodicNorm ⟨f, periodic⟩ ^ 2 = squareIntegral f ∧
    ContinuousPeriodicInner ⟨f, periodic⟩ ⟨f, periodic⟩ =
      ((ContinuousPeriodicNorm ⟨f, periodic⟩ ^ 2 : ℝ) : ℂ) := by
  have nonnegative := (lemma_5_2_5_b periodic).2.1
  rw [continuousInnerSelf periodic, Complex.ofReal_re] at nonnegative
  rw [ContinuousPeriodicNorm, p111_l20, continuousInnerSelf periodic, Complex.ofReal_re,
    Real.sq_sqrt nonnegative]
  exact ⟨rfl, rfl, rfl⟩

abbrev RootMeanSquareFormula := @p111_l33

/-- The root mean square is the nonnegative square root, PDF 111. -/
theorem p111_l43 (f : ContinuousPeriodicFunction) : 0 ≤ ContinuousPeriodicNorm f := by
  rw [(p111_l33 f.property).1]
  exact Real.sqrt_nonneg _

abbrev PeriodicNormNonnegative := p111_l43

/-- Example 5.2.6, PDF 111. Multiplying the two opposite
exponentials leaves the constant one on the whole unit interval. -/
theorem continuousHarmonicNorm (n : ℤ) :
    ContinuousPeriodicNorm ⟨harmonic n, (p109_l17 n).2.2⟩ = 1 := by
  have product (x : ℝ) : harmonic n x * conj (harmonic n x) = 1 := by
    unfold harmonic imaginaryExp
    rw [Chapter04.imaginaryExponentialConjugate, ← Chapter04.exercise_4_6_12_add,
      add_neg_cancel, Chapter04.complexExpZero]
  have periodic := (p109_l17 n).2.2
  have unit : ContinuousPeriodicInner ⟨harmonic n, periodic⟩ ⟨harmonic n, periodic⟩ = 1 := by
    apply (remark_5_2_4 periodic periodic).unique
    simp only [product, ComplexArea, remark_5_2_2, Chapter03.ClosedIntervalArea,
      if_pos zero_le_one, Complex.one_re, Complex.one_im]
    exact ⟨by simpa using Chapter03.RiemannArea.constant zero_le_one 1,
      Chapter03.RiemannArea.zero zero_le_one⟩
  rw [ContinuousPeriodicNorm, p111_l20, unit, Complex.one_re, Real.sqrt_one]

theorem example_5_2_6 :
    ContinuousPeriodicNorm ⟨harmonic 1, by simpa using (p109_l17 1).2.2⟩ = 1 := by
  simpa using continuousHarmonicNorm 1

abbrev FirstHarmonicUnitNorm := example_5_2_6

open Set

/-- The uniform norm on PDF 111 takes the supremum over the full real line. -/
noncomputable def p111_l65 (f : ℝ → ℂ) := sSup (range fun x => ‖f x‖)

noncomputable abbrev PeriodicSup := p111_l65

variable {f : ℝ → ℂ}

theorem periodicSupIsLeastUpperBound (periodic : ContinuousPeriodic f) :
    IsLUB (range fun x => ‖f x‖) (PeriodicSup f) := by
  obtain ⟨bound, _, estimate⟩ := lemma_5_1_5_a periodic
  refine isLUB_csSup (range_nonempty _) ⟨bound, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact estimate x

theorem periodicSupBound (periodic : ContinuousPeriodic f) (x : ℝ) :
    ‖f x‖ ≤ PeriodicSup f :=
  (periodicSupIsLeastUpperBound periodic).1 ⟨x, rfl⟩

theorem periodicSupLe {bound : ℝ} (estimate : ∀ x, ‖f x‖ ≤ bound) : PeriodicSup f ≤ bound :=
  csSup_le (range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact estimate x)

/-- The modulus of the sine wave attains its maximum at a quarter period. -/
theorem sineWaveMaximum : IsGreatest (range fun x => ‖sineWave 1 x‖) 1 := by
  constructor
  · refine ⟨1 / 4, ?_⟩
    change ‖sineWave 1 (1 / 4)‖ = 1
    have quarter : angle 1 (1 / 4) = Chapter04.firstSineZero / 2 := by
      unfold angle
      ring
    rw [sineWave, quarter, Chapter04.exercise_4_7_3_hint.1, Complex.ofReal_one, norm_one]
  · rintro _ ⟨x, rfl⟩
    change ‖sineWave 1 x‖ ≤ 1
    rw [sineWave, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr (Chapter04.theorem_4_7_2_a _).2.1

theorem p111_l66_sup : PeriodicSup (sineWave 1) = 1 := by
  have periodic : ContinuousPeriodic (sineWave 1) := by simpa using (p109_l17 1).1
  exact (periodicSupIsLeastUpperBound periodic).unique sineWaveMaximum.isLUB

abbrev SineWaveSupremum := p111_l66_sup

open Chapter03 Chapter04

theorem squaredSineWave (x : ℝ) :
    ‖sineWave 1 x‖ ^ 2 = 1 / 2 - (1 / 2) * (harmonic 2 x).re := by
  rw [sineWave, Complex.norm_real, Real.norm_eq_abs, sq_abs, harmonic, imaginaryExp,
    ← (theorem_4_7_2_f_parts _).1,
    show angle 2 x = angle 1 x + angle 1 x by unfold angle; ring,
    (theorem_4_7_2_d _ _).1]
  nlinarith [(theorem_4_7_2_a (angle 1 x)).1]

/-- The constant contributes one half. The second harmonic integrates to zero. -/
theorem sineSquareIntegral : squareIntegral (sineWave 1) = 1 / 2 := by
  have sine : ContinuousPeriodic (sineWave 1) := by simpa using (p109_l17 1).1
  have second : ContinuousPeriodic (harmonic 2) := by simpa using (p109_l17 2).2.2
  have cancellation : (∫ t in (0 : ℝ)..1, harmonic 2 t) = 0 := by
    simpa using harmonicPeriodIntegral (n := 2) (by decide)
  have realArea := (continuousComplexArea zero_le_one second.2).1
  rw [cancellation, Complex.zero_re, ClosedIntervalArea, if_pos zero_le_one] at realArea
  have combined := (RiemannArea.constant zero_le_one (1 / 2)).add (realArea.scale (-(1 / 2)))
  simp only [sub_zero, mul_one, mul_zero, add_zero, neg_mul, ← sub_eq_add_neg] at combined
  have area : RiemannArea (fun x => ‖sineWave 1 x‖ ^ 2) 0 1 (1 / 2) :=
    combined.congr (fun x _ => (squaredSineWave x).symm)
  exact (squareIntegralArea sine.2).lower.unique area.lower

theorem p111_l66 :
    ContinuousPeriodicNorm ⟨sineWave 1, by simpa using (p109_l17 1).1⟩ = 1 / Real.sqrt 2 := by
  have periodic : ContinuousPeriodic (sineWave 1) := by simpa using (p109_l17 1).1
  rw [(p111_l33 periodic).1]
  change Real.sqrt (squareIntegral (sineWave 1)) = _
  rw [sineSquareIntegral, Real.sqrt_div zero_le_one, Real.sqrt_one]

abbrev SineWaveRootMeanSquare := p111_l66

/-- PDF 111. Bound the squared modulus by the constant square
of the uniform norm, then compare the areas on the unit interval. -/
theorem p111_l70 (periodic : ContinuousPeriodic f) :
    0 ≤ ContinuousPeriodicNorm ⟨f, periodic⟩ ∧
    ContinuousPeriodicNorm ⟨f, periodic⟩ ≤ PeriodicSup f := by
  have nonnegative := (norm_nonneg _).trans (periodicSupBound periodic 0)
  refine ⟨p111_l43 _, le_of_sq_le_sq ?_ nonnegative⟩
  rw [(p111_l33 periodic).2.1]
  have upper : RiemannArea (fun _ => PeriodicSup f ^ 2) 0 1 (PeriodicSup f ^ 2) := by
    simpa using RiemannArea.constant zero_le_one (PeriodicSup f ^ 2)
  apply (squareIntegralArea periodic.2).mono upper
  intro x _
  exact pow_le_pow_left₀ (norm_nonneg _) (periodicSupBound periodic x) 2

abbrev RootMeanSquareLeSup := @p111_l70

/-- Lemma 5.2.7(a), PDF 111. The squared norm is exactly
the self inner product, which vanishes only at the zero function. -/
theorem lemma_5_2_7_a (periodic : ContinuousPeriodic f) :
    ContinuousPeriodicNorm ⟨f, periodic⟩ = 0 ↔ f = 0 := by
  have vanishing := (lemma_5_2_5_b periodic).2.2
  rwa [(p111_l33 periodic).2.2, Complex.ofReal_eq_zero, sq_eq_zero_iff] at vanishing

abbrev PeriodicNormDefinite := @lemma_5_2_7_a

/-- Exercise 5.2.3, PDF 112. The lower bound is strict for nonzero functions. -/
theorem exercise_5_2_3_bound (periodic : ContinuousPeriodic f) (nonzero : f ≠ 0) :
    0 < ContinuousPeriodicNorm ⟨f, periodic⟩ ∧
    ContinuousPeriodicNorm ⟨f, periodic⟩ ≤ PeriodicSup f := by
  obtain ⟨nonnegative, upper⟩ := p111_l70 periodic
  refine ⟨nonnegative.lt_of_ne ?_, upper⟩
  intro vanishing
  exact nonzero ((lemma_5_2_7_a periodic).mp vanishing.symm)

abbrev PositiveRootMeanSquareBound := @exercise_5_2_3_bound

end Tao.Analysis2.Chapter05
