import Zorich.MathematicalAnalysis2.Chapter10.ContinuousDifferentiability
import Zorich.MathematicalAnalysis2.Chapter10.SumOfPartialDifferentials
import Zorich.MathematicalAnalysis2.Chapter10.LinearContinuityCriterion

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Filter Topology
open scoped ENNReal

variable {K : Type*} [RCLike K] {Y E : Type*}
  [NormedAddCommGroup Y] [NormedSpace K Y] [NormedAddCommGroup E] [NormedSpace K E]

-- Apply (10.26) to unit inputs and (10.28) to arbitrary inputs.
private theorem normBoundOnUnits (A : continuousLinearSubspace K E Y) {C : ℝ}
    (positive : 0 ≤ C) (bound : ∀ u, ‖u‖ = 1 → ‖A.val u‖ ≤ C) :
    continuousLinearNorm K E Y A ≤ C := by
  apply ENNReal.toReal_le_of_le_ofReal positive
  rw [(formula_10_26 A.val).1, (formula_10_26 A.val).2]
  exact iSup₂_le fun u unit => ENNReal.ofReal_le_ofReal (bound u unit)

private theorem normOfValue (A : continuousLinearSubspace K E Y) (u : E) :
    ‖A.val u‖ ≤ continuousLinearNorm K E Y A * ‖u‖ :=
  formula_10_28 A.val ((finiteLinearNorm_iff_continuous A.val).mpr A.property) u

variable {m : ℕ} {X : Fin m → Type*}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace K (X i)]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Set (PiLp p X)} {f : PiLp p X → Y}
  (d : differentiableOnOpenSet K U f)

-- PDF 93:47–94:5. Take the partials of the differentiable mapping
-- from Proposition 3 of §10.3 at each point of the open set.
def partialDerivativeMapping (i : Fin m) (x : U) : continuousLinearSubspace K (X i) Y :=
  definition_10_3_4 (proposition_10_3_3 (d.2 x x.property) i).choose

private theorem totalAtPoint (x : U) : formula_10_51 d x = p088_l07 (d.2 x x.property) :=
  (proposition_10_3_1 (d.2 x x.property)).unique (derivativeMapping_at d x)
    (differentialAt_spec (d.2 x x.property))

theorem p093_l55 (x : U) (h : PiLp p X) :
    (formula_10_51 d x).val h = ∑ i, (partialDerivativeMapping d i x).val (h i) := by
  rw [totalAtPoint d x]
  exact formula_10_45 (d.2 x x.property) h

-- PDF 94:6–9. Subtract (10.45) at x from the formula at y = x + δ.
theorem formula_10_53 (x y : U) (h : PiLp p X) :
    (formula_10_51 d y - formula_10_51 d x).val h =
      ∑ i, (partialDerivativeMapping d i y - partialDerivativeMapping d i x).val (h i) := by
  change (formula_10_51 d y).val h - (formula_10_51 d x).val h = _
  rw [p093_l55 d y, p093_l55 d x, ← Finset.sum_sub_distrib]
  rfl

-- PDF 94:10–20. The lower bound follows by taking one nonzero
-- coordinate. The upper bound follows by summing over all coordinates.
theorem formula_10_54 (x y : U) :
    (∀ i, continuousLinearNorm K (X i) Y
        (partialDerivativeMapping d i y - partialDerivativeMapping d i x) ≤
      continuousLinearNorm K (PiLp p X) Y (formula_10_51 d y - formula_10_51 d x)) ∧
    continuousLinearNorm K (PiLp p X) Y (formula_10_51 d y - formula_10_51 d x) ≤
      ∑ i, continuousLinearNorm K (X i) Y
        (partialDerivativeMapping d i y - partialDerivativeMapping d i x) := by
  let difference := formula_10_51 d y - formula_10_51 d x
  let coordinate := fun i => partialDerivativeMapping d i y - partialDerivativeMapping d i x
  constructor
  · intro i
    apply normBoundOnUnits _ ENNReal.toReal_nonneg
    intro u unit
    have axis (z : U) : (partialDerivativeMapping d i z).val u =
        (formula_10_51 d z).val (PiLp.single p i u) := by
      rw [totalAtPoint d z]
      exact congrArg (fun A : X i →ₗ[K] Y => A u)
        (proposition_10_3_3 (d.2 z z.property) i).choose_spec
    change ‖(partialDerivativeMapping d i y).val u - (partialDerivativeMapping d i x).val u‖ ≤ _
    rw [axis y, axis x]
    have estimate := normOfValue difference (PiLp.single p i u)
    rw [PiLp.norm_single, unit, mul_one] at estimate
    exact estimate
  apply normBoundOnUnits _ (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  intro h unit
  rw [formula_10_53 d]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  have small : ‖h i‖ ≤ 1 := (PiLp.norm_apply_le h i).trans_eq unit
  exact (normOfValue (coordinate i) (h i)).trans
    (mul_le_of_le_one_right ENNReal.toReal_nonneg small)

-- Continuity into a transformation space uses the norm of the difference.
theorem operatorContinuityAtPoints {S : Type*} [TopologicalSpace S]
    (A : S → continuousLinearSubspace K E Y) :
    letI := p093_l09 K E Y
    Continuous A ↔ ∀ x, Tendsto (fun y => continuousLinearNorm K E Y (A y - A x)) (𝓝 x) (𝓝 0) := by
  letI := p093_l09 K E Y
  rw [continuous_iff_continuousAt]
  apply forall_congr'
  intro x
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  simp only [dist_eq_norm]
  rfl

-- PDF 94:21–22. Each difference of partials tends to zero when
-- the total difference does. Conversely their finite sum tends to zero.
theorem example_10_4_2 :
    formula_10_50 d.1 f ∈ p093_l15 K d.1 ↔
      ∀ i, letI := p093_l09 K (X i) Y; Continuous (partialDerivativeMapping d i) := by
  rw [p093_l20 d, operatorContinuityAtPoints]
  constructor
  · intro total i
    apply (operatorContinuityAtPoints _).mpr
    intro x
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (total x)
      (fun _ => ENNReal.toReal_nonneg) (fun y => (formula_10_54 d x y).1 i)
  intro partials x
  have each := fun i => (operatorContinuityAtPoints _).mp (partials i) x
  have total := tendsto_finsetSum Finset.univ (fun i _ => each i)
  rw [Finset.sum_const_zero] at total
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds total
    (fun _ => ENNReal.toReal_nonneg) (fun y => (formula_10_54 d x y).2)

abbrev DifferentialByPartialMappings := @p093_l55
abbrev DifferentialDifferenceByPartials := @formula_10_53
abbrev PartialDifferentialDifferenceBounds := @formula_10_54
abbrev ContinuousPartialDerivativesCriterion := @example_10_4_2

end
end Zorich.MathematicalAnalysis2.Chapter10
