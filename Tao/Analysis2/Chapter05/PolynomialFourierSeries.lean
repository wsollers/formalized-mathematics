import Tao.Analysis2.Chapter05.FourierCoefficients
import Tao.Analysis2.Chapter05.MeanSquareMetric

/-! Fourier inversion for trigonometric polynomials, PDF 115.
Corollary 5.3.6 identifies the coefficients on the original
frequency interval and makes every additional term vanish. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Filter Topology

def continuousFourierSum (M : ℕ) (f : ContinuousPeriodicFunction) : ℝ → ℂ :=
  trigSum M (ContinuousFourierTransform f)

/-- The original finite sum and every larger symmetric sum give f.
The bilateral series also sums to f since every finite set containing
the original frequencies already gives that same function. -/
theorem p115_l03 {f : ContinuousPeriodicFunction} {N : ℕ} {c : ℤ → ℂ}
    (expansion : f.val = trigSum N c) :
    (∀ M ≥ N, continuousFourierSum M f = f.val) ∧
    HasSum (fun n : ℤ => characterTerm
      (ContinuousPeriodicInner f (characterFunction n)) n) f.val := by
  have same : f = trigSumFunction N c := Subtype.ext expansion
  have coefficients : ContinuousFourierTransform f = truncated N c := by
    rw [same, transformOfTrigSum]
  have stabilizes (M : ℕ) (large : N ≤ M) : continuousFourierSum M f = f.val := by
    rw [continuousFourierSum, coefficients, padTrigSum large c, ← expansion]
  refine ⟨stabilizes, ?_⟩
  let term := fun n : ℤ => characterTerm (ContinuousFourierTransform f n) n
  change Tendsto (fun s : Finset ℤ => ∑ n ∈ s, term n) atTop (𝓝 f.val)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (frequencyBand N)] with s contains
  have finite : ∑ n ∈ frequencyBand N, term n = f.val := stabilizes N le_rfl
  refine finite.symm.trans (Finset.sum_subset contains ?_)
  intro n _ outside
  funext x
  simp [term, coefficients, characterTerm, truncated, outside]

abbrev FiniteFourierInversion := @p115_l03

def continuousCoefficientEnergy (M : ℕ) (f : ContinuousPeriodicFunction) : ℝ :=
  ∑ n ∈ frequencyBand M, ‖ContinuousFourierTransform f n‖ ^ 2

/-- PDF 115, lines 27–34. The finite Plancherel identity applied to
any sufficiently large partial sum already gives the squared norm of f. -/
theorem p115_l27 {f : ContinuousPeriodicFunction} {N M : ℕ} {c : ℤ → ℂ}
    (large : N ≤ M) (expansion : f.val = trigSum N c) :
    continuousCoefficientEnergy M f = ContinuousPeriodicNorm f ^ 2 := by
  have same : trigSumFunction M (ContinuousFourierTransform f) = f :=
    Subtype.ext ((p115_l03 expansion).1 M large)
  calc
    continuousCoefficientEnergy M f =
        ContinuousPeriodicNorm (trigSumFunction M (ContinuousFourierTransform f)) ^ 2 :=
      (corollary_5_3_6_norm M (ContinuousFourierTransform f)).symm
    _ = ContinuousPeriodicNorm f ^ 2 := by rw [same]

abbrev FiniteFourierEnergy := @p115_l27

/-- With a specified expansion, every nonzero coefficient occurs
in that very interval, even if some of its terms happen to vanish. -/
theorem supportWithinExpansion {f : ContinuousPeriodicFunction} {N : ℕ} {c : ℤ → ℂ}
    (expansion : f.val = trigSum N c) :
    Function.support (ContinuousFourierTransform f) ⊆ (frequencyBand N : Set ℤ) := by
  intro n nonzero
  change n ∈ frequencyBand N
  by_contra outside
  have beyond : n > N ∨ n < -(N : ℤ) := by
    rw [inFrequencyBand] at outside
    omega
  exact nonzero ((corollary_5_3_6 (f := f) N c expansion).2.1 n beyond).symm

/-- Remark 5.3.8, PDF 115. A polynomial has only finitely many
nonzero Fourier coefficients. -/
theorem remark_5_3_8_support {f : ContinuousPeriodicFunction} (polynomial : TrigPolynomial f.val) :
    ∃ N, ∀ n ∉ frequencyBand N, ContinuousFourierTransform f n = 0 := by
  obtain ⟨_, N, c, expansion⟩ := polynomial
  refine ⟨N, fun n outside => ?_⟩
  by_contra nonzero
  exact outside (supportWithinExpansion (f := f) expansion nonzero)

abbrev FiniteFourierSupport := @remark_5_3_8_support

/-- Remark 5.3.8, PDF 115. The same N works for both sums,
independently of the argument of the polynomial. -/
theorem remark_5_3_8 {f : ContinuousPeriodicFunction} (polynomial : TrigPolynomial f.val) :
    ∃ N, ∀ M ≥ N, continuousFourierSum M f = f.val ∧
      continuousCoefficientEnergy M f = ContinuousPeriodicNorm f ^ 2 := by
  obtain ⟨_, N, c, expansion⟩ := polynomial
  have inversion := (p115_l03 (f := f) expansion).1
  refine ⟨N, fun M large => ?_⟩
  exact ⟨inversion M large, p115_l27 (f := f) large expansion⟩

abbrev ExactFourierStabilization := @remark_5_3_8

open Chapter01 Chapter03

/-- PDF 115. The bilateral formula written with Fourier coefficients
is the expansion in the inner products with the characters. -/
theorem polynomialFourierInversion {f : ContinuousPeriodicFunction}
    (polynomial : TrigPolynomial f.val) :
    f.val = ∑' n : ℤ, characterTerm (ContinuousFourierTransform f n) n := by
  obtain ⟨_, N, c, expansion⟩ := polynomial
  exact (p115_l03 (f := f) expansion).2.tsum_eq.symm

/-- The finite expansion gives a single threshold for every argument
and every positive tolerance, including the case of a constant. -/
theorem p115_l15 {f : ContinuousPeriodicFunction} (polynomial : TrigPolynomial f.val) :
    UniformLimitIn dist (fun M => continuousFourierSum M f) f.val ∧
    PointwiseIn dist (fun M => continuousFourierSum M f) f.val := by
  obtain ⟨N, exactSums⟩ := remark_5_3_8 (f := f) polynomial
  have uniform : UniformLimitIn dist (fun M => continuousFourierSum M f) f.val := by
    intro ε positive
    refine ⟨N+1, by omega, fun M large x => ?_⟩
    change dist (continuousFourierSum M f x) (f.val x) < ε
    rwa [(exactSums M (by omega)).1, dist_self]
  exact ⟨uniform, exercise_3_2_2_a (distLaws ℂ) uniform⟩

abbrev PolynomialFourierConvergence := @p115_l15

open Chapter04

/-- PDF 115, lines 21–26. Evaluate at x and use the exponential
formula for each character. This gives the bilateral series and its
symmetric partial sums at the same point. -/
theorem p115_l22 {f : ContinuousPeriodicFunction} (polynomial : TrigPolynomial f.val) (x : ℝ) :
    HasSum (fun n : ℤ => ContinuousFourierTransform f n *
      complexExp (2 * (firstSineZero : ℂ) * Complex.I * n * x)) (f.val x) ∧
    Tendsto (fun M => ∑ n ∈ frequencyBand M, ContinuousFourierTransform f n *
      complexExp (2 * (firstSineZero : ℂ) * Complex.I * n * x)) atTop (𝓝 (f.val x)) := by
  simp_rw [← characterExponential]
  constructor
  · obtain ⟨_, N, c, expansion⟩ := polynomial
    have series : Tendsto (fun s : Finset ℤ =>
        ∑ n ∈ s, characterTerm (ContinuousFourierTransform f n) n) atTop (𝓝 f.val) :=
      (p115_l03 (f := f) expansion).2
    have evaluated := tendsto_pi_nhds.mp series x
    simp only [Finset.sum_apply, characterTerm] at evaluated
    exact evaluated
  · simp_rw [← trigSumAt]
    exact convergenceBridge.mp ((p115_l15 (f := f) polynomial).2 x)

abbrev PolynomialPointwiseFourierSeries := @p115_l22

/-- Plancherel for a trigonometric polynomial, PDF 115. Beyond its
given frequency interval every squared coefficient is zero. -/
theorem p115_l28 {f : ContinuousPeriodicFunction} (polynomial : TrigPolynomial f.val) :
    HasSum (fun n : ℤ => ‖ContinuousFourierTransform f n‖ ^ 2)
      (ContinuousPeriodicNorm f ^ 2) ∧
    Tendsto (fun M => continuousCoefficientEnergy M f) atTop (𝓝 (ContinuousPeriodicNorm f ^ 2)) := by
  constructor
  · obtain ⟨_, N, c, expansion⟩ := polynomial
    let energy := fun n : ℤ => ‖ContinuousFourierTransform f n‖ ^ 2
    have finite : ∑ n ∈ frequencyBand N, energy n = ContinuousPeriodicNorm f ^ 2 :=
      p115_l27 (f := f) le_rfl expansion
    change Tendsto (fun s : Finset ℤ => ∑ n ∈ s, energy n) atTop (𝓝 (ContinuousPeriodicNorm f ^ 2))
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (frequencyBand N)] with s contains
    refine finite.symm.trans (Finset.sum_subset contains ?_)
    intro n _ outside
    have zero : ContinuousFourierTransform f n = 0 := by
      by_contra nonzero
      exact outside (supportWithinExpansion (f := f) expansion nonzero)
    simp [energy, zero]
  · obtain ⟨N, exactSums⟩ := remark_5_3_8 (f := f) polynomial
    apply tendsto_const_nhds.congr'
    exact eventually_atTop.mpr ⟨N, fun M large => (exactSums M large).2.symm⟩

abbrev PolynomialPlancherelFormula := @p115_l28

def continuousPartialFourierMap (f : ContinuousPeriodicFunction) (M : ℕ) : PeriodicMap :=
  asPeriodic (periodicTrigSum M (ContinuousFourierTransform f))

/-- Remark 5.3.8, PDF 115. For the scalar identity, regard each
energy as a constant periodic function. Both sums stabilize at the
same threshold, so the uniform bounds also give mean square bounds. -/
theorem p115_l40 {f : ContinuousPeriodicFunction} (polynomial : TrigPolynomial f.val) :
    ConvergesIn MeanSquareDistance 1 (continuousPartialFourierMap f) (asPeriodic f.property) ∧
    UniformLimitIn dist (fun M (_ : ℝ) => (continuousCoefficientEnergy M f : ℂ))
      (fun _ => ((ContinuousPeriodicNorm f ^ 2 : ℝ) : ℂ)) ∧
    PointwiseIn dist (fun M (_ : ℝ) => (continuousCoefficientEnergy M f : ℂ))
      (fun _ => ((ContinuousPeriodicNorm f ^ 2 : ℝ) : ℂ)) ∧
    ConvergesIn MeanSquareDistance 1
      (fun M => asPeriodic (p109_l18 (continuousCoefficientEnergy M f : ℂ)))
      (asPeriodic (p109_l18 ((ContinuousPeriodicNorm f ^ 2 : ℝ) : ℂ))) := by
  obtain ⟨N, exactSums⟩ := remark_5_3_8 (f := f) polynomial
  have uniform : UniformLimitIn dist (fun M (_ : ℝ) => (continuousCoefficientEnergy M f : ℂ))
      (fun _ => ((ContinuousPeriodicNorm f ^ 2 : ℝ) : ℂ)) := by
    intro ε positive
    refine ⟨N+1, by omega, fun M large x => ?_⟩
    change dist (continuousCoefficientEnergy M f : ℂ) ((ContinuousPeriodicNorm f ^ 2 : ℝ) : ℂ) < ε
    rwa [(exactSums M (by omega)).2, dist_self]
  refine ⟨?_, uniform, exercise_3_2_2_a (distLaws ℂ) uniform, ?_⟩
  · exact exercise_5_2_6_a (continuousPartialFourierMap f) (asPeriodic f.property)
      (p115_l15 (f := f) polynomial).1
  · exact exercise_5_2_6_a (fun M => asPeriodic (p109_l18 (continuousCoefficientEnergy M f : ℂ)))
      (asPeriodic (p109_l18 ((ContinuousPeriodicNorm f ^ 2 : ℝ) : ℂ))) uniform

abbrev PolynomialMeanSquareInversion := @p115_l40

end

end Tao.Analysis2.Chapter05
