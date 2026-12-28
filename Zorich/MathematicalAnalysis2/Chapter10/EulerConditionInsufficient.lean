import Zorich.MathematicalAnalysis2.Chapter10.EulerVariationValues

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Filter Topology

-- PDF 111:27–28. The opposite variations used to test the
-- Euler solution tend to it in the norm of the space of curves.
theorem continuousParabolicVariation : Continuous parabolicPath := by
  have linear : parabolicPath = fun c : ℝ => c • parabolicPath 1 := by
    funext c
    apply Subtype.ext
    apply Prod.ext
    · apply ContinuousMap.ext
      intro x
      change c * (x.val ^ 2 - x.val) = c * (1 * (x.val ^ 2 - x.val))
      rw [one_mul]
    apply ContinuousMap.ext
    intro x
    change c * (2 * x.val - 1) = c * (1 * (2 * x.val - 1))
    rw [one_mul]
  rw [linear]
  exact continuous_id.smul continuous_const

theorem eulerParabolaNotExtremum :
    ¬ affineExtremum (formula_10_71 0 1 eulerTestPolynomial)
      (fixedEndpointCurves zero_le_one 0 0) (parabolicPath 0) := by
  let F := formula_10_71 0 1 eulerTestPolynomial
  let S := (fixedEndpointCurves zero_le_one 0 0 : Set (differentiableCurves 0 1))
  have near : Tendsto parabolicPath (𝓝 0) (𝓝[S] (parabolicPath 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuousParabolicVariation.continuousAt,
      Eventually.of_forall parabolicPathFixed⟩
  have signs : ∀ᶠ c in 𝓝[>] (0 : ℝ),
      F (parabolicPath c) < F (parabolicPath 0) ∧
      F (parabolicPath 0) < F (parabolicPath (-c)) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds zero_lt_one)] with c positive small
    exact eulerVariationSigns positive small
  rintro (minimum | maximum)
  · have lower : ∀ᶠ c in 𝓝 (0 : ℝ), F (parabolicPath 0) ≤ F (parabolicPath c) :=
      near.eventually minimum
    obtain ⟨c, inequalities, bound⟩ := (signs.and (lower.filter_mono nhdsWithin_le_nhds)).exists
    exact inequalities.1.not_ge bound
  have reverse : Tendsto (fun c : ℝ => -c) (𝓝[>] 0) (𝓝 0) := by
    simpa only [ContinuousWithinAt, neg_zero] using
      (continuous_neg.continuousAt (x := (0 : ℝ))).continuousWithinAt
        (s := Ioi (0 : ℝ))
  have upper : ∀ᶠ c in 𝓝[>] (0 : ℝ), F (parabolicPath (-c)) ≤ F (parabolicPath 0) :=
    (near.comp reverse).eventually maximum
  obtain ⟨c, inequalities, bound⟩ := (signs.and upper).exists
  exact inequalities.2.not_ge bound

-- Two distinct solutions of the same smooth fixed-endpoint
-- problem satisfy (10.80). The first admits nearby variations
-- giving both smaller and larger values of the functional.
theorem p111_l27 :
    ∃ (L : LagrangianPoint → ℝ) (f g : differentiableCurves 0 1),
      continuousOrder ℝ univ L 2 ∧ f ≠ g ∧
      solvesFixedEuler L f ∧ solvesFixedEuler L g ∧
      ¬ affineExtremum (formula_10_71 0 1 L) (fixedEndpointCurves zero_le_one 0 0) f := by
  refine ⟨eulerTestPolynomial, parabolicPath 0, parabolicPath 1, eulerTestPolynomialRegular,
    ?_, eulerParabolaSolves (Or.inl rfl), eulerParabolaSolves (Or.inr rfl),
    eulerParabolaNotExtremum⟩
  intro same
  let middle : Icc (0 : ℝ) 1 := ⟨1 / 2, by constructor <;> norm_num⟩
  have equality := congrArg (fun h : differentiableCurves 0 1 => h.val.1 middle) same
  change 0 * ((1 / 2 : ℝ) ^ 2 - 1 / 2) = 1 * ((1 / 2 : ℝ) ^ 2 - 1 / 2) at equality
  norm_num at equality

abbrev EulerEquationDoesNotEnsureExtremum := p111_l27

end
end Zorich.MathematicalAnalysis2.Chapter10
