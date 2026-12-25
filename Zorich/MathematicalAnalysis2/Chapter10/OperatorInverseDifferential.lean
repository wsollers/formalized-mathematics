import Zorich.MathematicalAnalysis2.Chapter10.InverseExpansion
import Zorich.MathematicalAnalysis2.Chapter10.LinearityOfDifferentiation
import Mathlib.Tactic.Abel

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Topology

variable {K : Type*} [RCLike K] {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  {A : X →L[K] Y}

-- Proposition 2 supplies a neighborhood of A inside the domain of
-- inversion. If its inverse is zero, the domain consists of a single point.
theorem interiorOfInvertibleOperators [CompleteSpace X]
    (member : A ∈ invertibleOperators K X Y) :
    A ∈ interior (invertibleOperators K X Y) := by
  rw [mem_interior_iff_mem_nhds]
  by_cases zero : operatorInverse A = 0
  · have allZero (y : Y) : y = 0 := by
      have fixed := (operatorInverse_spec member).2 y
      rw [← fixed, zero]
      exact map_zero A
    apply Filter.Eventually.of_forall
    intro C
    have same : C = A := by
      ext x
      exact (allZero _).trans (allZero _).symm
    exact same.symm ▸ member
  apply Metric.mem_nhds_iff.mpr
  refine ⟨‖operatorInverse A‖⁻¹, inv_pos.mpr (norm_pos_iff.mpr zero), ?_⟩
  intro C nearby
  rw [Metric.mem_ball, dist_eq_norm] at nearby
  have perturbed := (proposition_10_3_2 member).1 (C - A) nearby
  rwa [add_sub_cancel] at perturbed

-- Fix B = A⁻¹. The map h ↦ −BhB is continuous linear since it is
-- the negative of left composition followed by right composition.
def inverseLinearPart (B : Y →L[K] X) : (X →L[K] Y) →L[K] (Y →L[K] X) :=
  -(((ContinuousLinearMap.compL K Y X X).flip B).comp (ContinuousLinearMap.compL K X Y X B))

-- PDF 85:16–22. Read the linear part and remainder directly from (10.33).
theorem p085_l16 [CompleteSpace X] (member : A ∈ invertibleOperators K X Y) :
    ∃ d : definition_10_3_1 (invertibleOperators K X Y) operatorInverse A K,
      ∀ h, (differentialAt d).val h =
        -(((operatorInverse A).comp h).comp (operatorInverse A)) := by
  let B := operatorInverse A
  let R := fun h => operatorInverse (A + h) - (B - (B.comp h).comp B)
  have expansion : formula_10_31 (invertibleOperators K X Y) operatorInverse A
      (textbookOperator (inverseLinearPart B)) R := by
    refine ⟨?_, (formula_10_33 member).mono nhdsWithin_le_nhds⟩
    intro h _
    change operatorInverse (A + h) - B =
      -((B.comp h).comp B) + (operatorInverse (A + h) - (B - (B.comp h).comp B))
    abel
  obtain ⟨d, linearPart⟩ := differentialOfExpansion (interiorOfInvertibleOperators member) expansion
  refine ⟨d, fun h => ?_⟩
  rw [linearPart]
  rfl

abbrev DifferentialOfOperatorInversion := @p085_l16

end
end Zorich.MathematicalAnalysis2.Chapter10
