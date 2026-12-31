import Tao.Analysis2.Chapter05.PolynomialFourierSeries
import Tao.Analysis2.Chapter05.PeriodicApproximation

/-! PDF 120, proof of Theorem 5.5.1. Pair the residual with a
character in the band and expand the finite sum by linearity. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

def periodicDifference (f g : ContinuousPeriodicFunction) : ContinuousPeriodicFunction :=
  ⟨f.val - g.val, (lemma_5_1_5_b f.property g.property 0).2.1⟩

def continuousProjection (N : ℕ) (f : ContinuousPeriodicFunction) : ContinuousPeriodicFunction :=
  trigSumFunction N (ContinuousFourierTransform f)

def projectionResidual (N : ℕ) (f : ContinuousPeriodicFunction) : ContinuousPeriodicFunction :=
  periodicDifference f (continuousProjection N f)

theorem continuousInnerDifferenceLeft (f g h : ContinuousPeriodicFunction) :
    ContinuousPeriodicInner (periodicDifference f g) h =
      ContinuousPeriodicInner f h - ContinuousPeriodicInner g h := by
  have addBack : (⟨(periodicDifference f g).val + g.val,
      sumPeriodic (periodicDifference f g).property g.property⟩ : ContinuousPeriodicFunction) = f :=
    Subtype.ext (sub_add_cancel f.val g.val)
  have linear := (lemma_5_2_5_c (periodicDifference f g).property g.property h.property 0).1
  rw [addBack] at linear
  exact eq_sub_of_add_eq linear.symm

/-- Every term except the one at m has zero inner product with eₘ.
The term at m cancels the mth coefficient of f. -/
theorem p120_l36 (f : ContinuousPeriodicFunction) {N : ℕ} {m : ℤ}
    (included : m ∈ frequencyBand N) :
    ContinuousPeriodicInner (projectionResidual N f) (characterFunction m) = 0 := by
  rw [projectionResidual, continuousInnerDifferenceLeft, continuousProjection,
    continuousInnerTrigSum, Finset.sum_eq_single_of_mem m included]
  · rw [(lemma_5_3_5 m m).1, if_pos rfl, mul_one]
    exact sub_self _
  · intro n _ distinct
    rw [(lemma_5_3_5 n m).1, if_neg distinct, mul_zero]

abbrev FourierResidualAgainstCharacter := @p120_l36

open scoped ComplexConjugate

private theorem swapPairing (f g : ContinuousPeriodicFunction) :
    ContinuousPeriodicInner g f = conj (ContinuousPeriodicInner f g) :=
  lemma_5_2_5_a f.property g.property

/-- PDF 120, lines 43–44. Extend the coefficients of P by zero.
The difference of the two polynomials is a single sum in the
larger frequency interval. Pair each of its terms with the residual. -/
theorem p120_l43 (f : ContinuousPeriodicFunction) {M N : ℕ}
    (included : M ≤ N) (c : ℤ → ℂ) :
    ContinuousPeriodicInner (projectionResidual N f)
      (periodicDifference (continuousProjection N f) (trigSumFunction M c)) = 0 := by
  let coefficient := fun n => ContinuousFourierTransform f n - truncated M c n
  have expansion : periodicDifference (continuousProjection N f) (trigSumFunction M c) =
      trigSumFunction N coefficient := by
    apply Subtype.ext
    change trigSum N (ContinuousFourierTransform f) - trigSum M c = trigSum N coefficient
    rw [← padTrigSum included c]
    funext x
    simp only [Pi.sub_apply, trigSumAt, coefficient, sub_mul, Finset.sum_sub_distrib]
  rw [expansion, swapPairing (trigSumFunction N coefficient), continuousInnerTrigSum]
  have vanishes : (∑ n ∈ frequencyBand N, coefficient n *
      ContinuousPeriodicInner (characterFunction n) (projectionResidual N f)) = 0 := by
    apply Finset.sum_eq_zero
    intro n inside
    rw [swapPairing (projectionResidual N f), p120_l36 f inside, map_zero, mul_zero]
  rw [vanishes, map_zero]

abbrev FourierProjectionOrthogonal := @p120_l43

/-- PDF 120, lines 45–49. The comparison error is the sum
of the residual and the difference of the two polynomials. -/
theorem p120_l46 (f : ContinuousPeriodicFunction) {M N : ℕ}
    (included : M ≤ N) (c : ℤ → ℂ) :
    ContinuousPeriodicNorm (periodicDifference f (trigSumFunction M c)) ^ 2 =
      ContinuousPeriodicNorm (projectionResidual N f) ^ 2 +
      ContinuousPeriodicNorm (periodicDifference (continuousProjection N f)
        (trigSumFunction M c)) ^ 2 := by
  let residual := projectionResidual N f
  let difference := periodicDifference (continuousProjection N f) (trigSumFunction M c)
  have split : (⟨residual.val + difference.val, sumPeriodic residual.property
      difference.property⟩ : ContinuousPeriodicFunction) =
      periodicDifference f (trigSumFunction M c) :=
    Subtype.ext (sub_add_sub_cancel f.val (continuousProjection N f).val (trigSum M c))
  have squares := lemma_5_2_7_d residual.property difference.property (p120_l43 f included c)
  rwa [split] at squares

abbrev FourierProjectionPythagoras := @p120_l46

/-- PDF 120. Drop the nonnegative square in the orthogonal
decomposition and use nonnegativity of the comparison norm. -/
theorem p120_l51 (f : ContinuousPeriodicFunction) {M N : ℕ}
    (included : M ≤ N) (c : ℤ → ℂ) :
    ContinuousPeriodicNorm (projectionResidual N f) ≤
      ContinuousPeriodicNorm (periodicDifference f (trigSumFunction M c)) := by
  apply le_of_sq_le_sq _ (p111_l43 _)
  rw [p120_l46 f included c]
  exact le_add_of_nonneg_right (sq_nonneg _)

abbrev FourierProjectionBestApproximation := @p120_l51

/-- In the printed application the comparison polynomial
approximates f uniformly to within ε. -/
theorem projectionErrorBound (f : ContinuousPeriodicFunction) {M N : ℕ}
    (included : M ≤ N) (c : ℤ → ℂ) {ε : ℝ}
    (uniform : PeriodicSup (f.val - trigSum M c) ≤ ε) :
    ContinuousPeriodicNorm (projectionResidual N f) ≤ ε := by
  let comparison := periodicDifference f (trigSumFunction M c)
  exact (p120_l51 f included c).trans ((p111_l70 comparison.property).2.trans uniform)

/-- Theorem 5.5.1, PDF 120. Use one uniformly approximating
polynomial for every cutoff larger than its degree. -/
theorem theorem_5_5_1 (f : ContinuousPeriodicFunction) :
    Chapter01.ConvergesIn MeanSquareDistance 1 (continuousPartialFourierMap f)
      (asPeriodic f.property) := by
  intro ε positive
  obtain ⟨P, ⟨_, M, c, expansion⟩, uniform⟩ := theorem_5_4_1 f.property positive
  rw [expansion] at uniform
  refine ⟨M + 1, by omega, fun N large => ?_⟩
  rw [exercise_5_2_4.symm]
  exact projectionErrorBound f (show M ≤ N by omega) c uniform

abbrev FourierTheorem := theorem_5_5_1

open Filter Topology

/-- PDF 120, lines 16–26. The distance of the symmetric partial
sum from f is the norm of the residual, by symmetry of the metric. -/
theorem p120_l17 (f : ContinuousPeriodicFunction) :
    Tendsto (fun N => ContinuousPeriodicNorm (projectionResidual N f)) atTop (𝓝 0) := by
  have distances := (Chapter03.p053_l03 exercise_5_2_4 ..).1.mp (theorem_5_5_1 f)
  simp_rw [exercise_5_2_4.symm _ (asPeriodic f.property)] at distances
  exact distances

abbrev FourierRootMeanSquareLimit := p120_l17

end

end Tao.Analysis2.Chapter05
