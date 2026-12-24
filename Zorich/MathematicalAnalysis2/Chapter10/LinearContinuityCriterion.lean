import Zorich.MathematicalAnalysis2.Chapter10.ContinuousTransformationCriterion
import Zorich.MathematicalAnalysis2.Chapter10.UnboundedSequenceOperator

namespace Zorich.MathematicalAnalysis2.Chapter10
open scoped ENNReal

variable {K : Type*} [RCLike K] {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]

-- Proposition 1 for one variable. Forming the one-tuple and
-- projecting onto its sole coordinate are both continuous.
theorem finiteLinearNorm_iff_continuous (A : X →ₗ[K] Y) :
    linearTransformationNorm A < ∞ ↔ Continuous A := by
  let tupleMap := (p066_l23 K X Y).symm A
  have criterion : definition_10_2_3 tupleMap < ∞ ↔ Continuous tupleMap :=
    (proposition_10_2_1 tupleMap).out 0 2
  unfold linearTransformationNorm
  rw [criterion]
  constructor
  · intro continuous
    have embed : Continuous (fun x : X => fun _ : Fin 1 => x) :=
      continuous_pi fun _ => continuous_id
    exact continuous.comp embed
  intro continuous
  exact continuous.comp (continuous_apply (0 : Fin 1))

-- PDF 74:3–6. A failure of continuity forces the domain to be
-- infinite dimensional, since in finite dimension the norm is finite.
theorem infiniteDomainOfDiscontinuousMap (A : X →ₗ[K] Y) (failure : ¬Continuous A) :
    ¬FiniteDimensional K X := by
  intro finite
  exact failure ((finiteLinearNorm_iff_continuous A).mp (finiteLinearTransformationNorm A))

-- The sequence operator in Example 1 is considered with exactly
-- the norm induced by the inclusion into ℓᵖ used in Example 1′.
theorem p074_l03 (K : Type) [RCLike K] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    let structureOnSequences := NormedAddCommGroup.induced _ _ (finiteSequenceInclusion K p)
      (finiteSequenceInclusion_injective K p)
    let normTopology :=
      structureOnSequences.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    ¬@Continuous _ _ normTopology normTopology (example_10_2_1 K).1.toLinearMap := by
  letI := NormedAddCommGroup.induced _ _ (finiteSequenceInclusion K p)
    (finiteSequenceInclusion_injective K p)
  letI := NormedSpace.induced K _ _ (finiteSequenceInclusion K p)
  dsimp only
  intro continuous
  have finite : positionWeightedNorm K p < ∞ :=
    (finiteLinearNorm_iff_continuous (example_10_2_1 K).1.toLinearMap).mpr continuous
  exact finite.ne (example_10_2_1_prime K p).1

abbrev DiscontinuousPositionWeighting := p074_l03

end Zorich.MathematicalAnalysis2.Chapter10
