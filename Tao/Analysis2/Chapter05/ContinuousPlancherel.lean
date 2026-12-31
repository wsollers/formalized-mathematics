import Tao.Analysis2.Chapter05.FourierProjection
import Tao.Analysis2.Chapter05.SymmetricFrequencySums

/-! Theorem 5.5.4, PDF 122. Compare the norm of a partial sum
with the norm of f by applying the triangle inequality twice. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Filter Topology

private theorem normByDifference (f g : ContinuousPeriodicFunction) :
    ContinuousPeriodicNorm f ≤
      ContinuousPeriodicNorm (periodicDifference f g) + ContinuousPeriodicNorm g := by
  let difference := periodicDifference f g
  have addBack : f = ⟨difference.val + g.val, sumPeriodic difference.property g.property⟩ :=
    Subtype.ext (sub_add_cancel f.val g.val).symm
  exact (congrArg ContinuousPeriodicNorm addBack).le.trans
    (lemma_5_2_7_c difference.property g.property)

/-- PDF 122, lines 11–30. For each sufficiently large N the norm
of the residual is less than ε. Reversing its sign preserves the
norm, so the same bound works for both triangle inequalities. -/
theorem p122_l20 (f : ContinuousPeriodicFunction) {ε : ℝ} (positive : 0 < ε) :
    ∀ᶠ N in atTop, ContinuousPeriodicNorm f - ε ≤ ContinuousPeriodicNorm (continuousProjection N f) ∧
      ContinuousPeriodicNorm (continuousProjection N f) ≤ ContinuousPeriodicNorm f + ε := by
  filter_upwards [(p120_l17 f).eventually (gt_mem_nhds positive)] with N small
  let partialSum := continuousProjection N f
  have lower := normByDifference f partialSum
  have upper := normByDifference partialSum f
  have symmetry : ContinuousPeriodicNorm (periodicDifference partialSum f) =
      ContinuousPeriodicNorm (periodicDifference f partialSum) :=
    exercise_5_2_4.symm (asPeriodic partialSum.property) (asPeriodic f.property)
  rw [symmetry] at upper
  change ContinuousPeriodicNorm (periodicDifference f partialSum) < ε at small
  refine ⟨sub_le_iff_le_add.mpr ?_, ?_⟩
  · exact lower.trans ((add_le_add small.le le_rfl).trans_eq (add_comm _ _))
  · exact upper.trans ((add_le_add small.le le_rfl).trans_eq (add_comm _ _))

abbrev FourierNormSqueeze := @p122_l20

/-- Corollary 5.3.6 computes the squared norm of a polynomial.
The root mean square is nonnegative, fixing the sign of its root. -/
theorem normOfTrigSum (N : ℕ) (coefficients : ℤ → ℂ) :
    ContinuousPeriodicNorm (trigSumFunction N coefficients) =
      Real.sqrt (∑ n ∈ frequencyBand N, ‖coefficients n‖ ^ 2) := by
  rw [← corollary_5_3_6_norm N coefficients, Real.sqrt_sq (p111_l43 _)]

/-- PDF 122, lines 31–46. Use the Fourier coefficients of f as
the polynomial coefficients on the interval from −N to N. -/
theorem p122_l31 (f : ContinuousPeriodicFunction) (N : ℕ) :
    ContinuousPeriodicNorm (continuousProjection N f) =
      Real.sqrt (continuousCoefficientEnergy N f) :=
  normOfTrigSum N (ContinuousFourierTransform f)

abbrev PartialFourierNorm := p122_l31

def zeroPeriodicFunction : ContinuousPeriodicFunction := ⟨0, p109_l18 0⟩

/-- PDF 122, lines 47–58. At zero the unsquared lower bound is
negative. Squaring it gives a strictly positive number for every
positive tolerance, while all finite energies and their limsup vanish. -/
theorem p122_l47_counterexample {ε : ℝ} (positive : 0 < ε) :
    zeroPeriodicFunction.val = 0 ∧
    (∀ N, continuousCoefficientEnergy N zeroPeriodicFunction <
      (ContinuousPeriodicNorm zeroPeriodicFunction - ε) ^ 2) ∧
    limsup (fun N => continuousCoefficientEnergy N zeroPeriodicFunction) atTop <
      (ContinuousPeriodicNorm zeroPeriodicFunction - ε) ^ 2 := by
  have zeroNorm : ContinuousPeriodicNorm zeroPeriodicFunction = 0 :=
    (lemma_5_2_7_a zeroPeriodicFunction.property).mpr rfl
  have coefficients (n : ℤ) : ContinuousFourierTransform zeroPeriodicFunction n = 0 := by
    have bound : ‖ContinuousFourierTransform zeroPeriodicFunction n‖ ≤
        ContinuousPeriodicNorm zeroPeriodicFunction * ContinuousPeriodicNorm (characterFunction n) :=
      lemma_5_2_7_b zeroPeriodicFunction.property (p113_l29 n)
    rw [zeroNorm, zero_mul] at bound
    exact norm_eq_zero.mp (le_antisymm bound (norm_nonneg _))
  have energy (N : ℕ) : continuousCoefficientEnergy N zeroPeriodicFunction = 0 := by
    simp [continuousCoefficientEnergy, coefficients]
  have limit : Tendsto (fun N => continuousCoefficientEnergy N zeroPeriodicFunction) atTop
      (𝓝 0) := by
    simp_rw [energy]
    exact tendsto_const_nhds
  have strict : 0 < (ContinuousPeriodicNorm zeroPeriodicFunction - ε) ^ 2 := by
    rw [zeroNorm, zero_sub, neg_sq]
    exact sq_pos_of_pos positive
  exact ⟨rfl, fun N => (energy N).trans_lt strict, limit.limsup_eq.trans_lt strict⟩

abbrev SquaredLowerBoundFailsAtZero := @p122_l47_counterexample

/-- Correction to PDF 122, lines 47–51. The norm of the partial sum
is nonnegative, so the maximum with zero remains a lower bound.
Both inequalities can now be squared without changing direction. -/
theorem p122_l47_corrected (f : ContinuousPeriodicFunction) {ε : ℝ} (positive : 0 < ε) :
    ∀ᶠ N in atTop,
      (max 0 (ContinuousPeriodicNorm f - ε)) ^ 2 ≤ continuousCoefficientEnergy N f ∧
      continuousCoefficientEnergy N f ≤ (ContinuousPeriodicNorm f + ε) ^ 2 := by
  filter_upwards [p122_l20 f positive] with N bounds
  have nonnegative := p111_l43 (continuousProjection N f)
  have lower := max_le nonnegative bounds.1
  have squared : ContinuousPeriodicNorm (continuousProjection N f) ^ 2 =
      continuousCoefficientEnergy N f := by
    rw [p122_l31, Real.sq_sqrt]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← squared]
  exact ⟨pow_le_pow_left₀ (le_max_left ..) lower 2,
    pow_le_pow_left₀ nonnegative bounds.2 2⟩

abbrev TruncatedEnergyBounds := @p122_l47_corrected

/-- Each larger frequency band adds only nonnegative terms.
With tolerance one the upper estimate eventually bounds the
energies. Monotonicity extends this bound to all cutoffs. -/
theorem energyHasLimit (f : ContinuousPeriodicFunction) :
    Tendsto (fun N => continuousCoefficientEnergy N f) atTop
      (𝓝 (limsup (fun N => continuousCoefficientEnergy N f) atTop)) := by
  have increasing : Monotone (fun N => continuousCoefficientEnergy N f) := by
    intro m n included
    exact Finset.sum_le_sum_of_subset_of_nonneg (bandMonotone included)
      (fun _ _ _ => sq_nonneg _)
  obtain ⟨threshold, tail⟩ := eventually_atTop.mp (p122_l47_corrected f zero_lt_one)
  have bounded : BddAbove (Set.range fun n => continuousCoefficientEnergy n f) := by
    refine ⟨(ContinuousPeriodicNorm f + 1) ^ 2, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (increasing (le_max_left n threshold)).trans (tail _ (le_max_right n threshold)).2
  have converges := tendsto_atTop_ciSup increasing bounded
  rw [converges.limsup_eq]
  exact converges

/-- PDF 122, lines 52–58. Pass both corrected inequalities to the
limit superior, keeping the tolerance fixed. -/
theorem p122_l52 (f : ContinuousPeriodicFunction) {ε : ℝ} (positive : 0 < ε) :
    (max 0 (ContinuousPeriodicNorm f - ε)) ^ 2 ≤
      limsup (fun N => continuousCoefficientEnergy N f) atTop ∧
    limsup (fun N => continuousCoefficientEnergy N f) atTop ≤
      (ContinuousPeriodicNorm f + ε) ^ 2 := by
  have bounds := p122_l47_corrected f positive
  have converges := energyHasLimit f
  exact ⟨ge_of_tendsto converges (bounds.mono fun _ estimate => estimate.1),
    le_of_tendsto converges (bounds.mono fun _ estimate => estimate.2)⟩

abbrev LimitSuperiorEnergyBounds := @p122_l52

/-- PDF 122, lines 59–67. Squeeze the fixed limit superior between
the corrected bounds as ε decreases to zero. The lower estimate
also tends to the squared norm when f is the zero function. -/
theorem p122_l59 (f : ContinuousPeriodicFunction) :
    limsup (fun N => continuousCoefficientEnergy N f) atTop = ContinuousPeriodicNorm f ^ 2 := by
  let functionNorm := ContinuousPeriodicNorm f
  let energy := limsup (fun N => continuousCoefficientEnergy N f) atTop
  have lower : Tendsto (fun ε => (max 0 (functionNorm - ε)) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (functionNorm ^ 2)) := by
    have continuous : Continuous (fun ε => (max 0 (functionNorm - ε)) ^ 2) := by fun_prop
    have nonnegative : 0 ≤ functionNorm := p111_l43 f
    simpa only [sub_zero, max_eq_right nonnegative] using
      (continuous.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have upper : Tendsto (fun ε => (functionNorm + ε) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (functionNorm ^ 2)) := by
    have continuous : Continuous (fun ε => (functionNorm + ε) ^ 2) := by fun_prop
    simpa only [add_zero] using
      (continuous.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have squeezed : Tendsto (fun _ => energy) (𝓝[>] (0 : ℝ)) (𝓝 (functionNorm ^ 2)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
    · filter_upwards [self_mem_nhdsWithin] with ε positive
      exact (p122_l52 f positive).1
    · filter_upwards [self_mem_nhdsWithin] with ε positive
      exact (p122_l52 f positive).2
  exact tendsto_nhds_unique tendsto_const_nhds squeezed

abbrev PlancherelLimitSuperior := p122_l59

/-- Plancherel's theorem (also called Parseval's theorem),
PDF 121–122. The symmetric sums converge to the squared norm.
Nonnegativity gives the sum over all integers and absolute convergence. -/
theorem theorem_5_5_4 (f : ContinuousPeriodicFunction) :
    HasSum (fun n => ‖ContinuousFourierTransform f n‖ ^ 2) (ContinuousPeriodicNorm f ^ 2) ∧
    Summable (fun n => |‖ContinuousFourierTransform f n‖ ^ 2|) := by
  have symmetric := energyHasLimit f
  rw [p122_l59 f] at symmetric
  have series : HasSum (fun n => ‖ContinuousFourierTransform f n‖ ^ 2)
      (ContinuousPeriodicNorm f ^ 2) :=
    symmetricNonnegative (fun _ => sq_nonneg _) symmetric
  refine ⟨series, ?_⟩
  simpa only [abs_of_nonneg (sq_nonneg (_ : ℝ))] using series.summable

abbrev PlancherelTheorem := theorem_5_5_4

end

end Tao.Analysis2.Chapter05
