import Zorich.MathematicalAnalysis2.Chapter10.DifferentialChainRule

namespace Zorich.MathematicalAnalysis2.Chapter10
open Asymptotics Filter Topology

variable {K : Type*} [RCLike K] {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  {U : Set X} {V : Set Y} {x : X} {f : X → Y} {g : Y → X}

-- PDF 80:17–31. Rule c. The printed continuity of f is also a consequence
-- of differentiability. Only the inverse needs a separate continuity argument.
theorem p080_l17 (openU : IsOpen U) (openV : IsOpen V)
    (point : x ∈ U) (image : f x ∈ V) (_continuous : ContinuousAt f x)
    (inverse : Set.InvOn g f (U ∩ f ⁻¹' V) V) (back : Set.MapsTo g V U)
    (inverseContinuous : ContinuousAt g (f x)) (d : definition_10_3_1 U f x K)
    (B : continuousLinearSubspace K Y X)
    (inverseLinear : Function.LeftInverse B.val (differentialAt d).val ∧
      Function.RightInverse B.val (differentialAt d).val) :
    ∃ dg : definition_10_3_1 V g (f x) K, differentialAt dg = B := by
  obtain ⟨_, α, expansion⟩ := differentialAt_spec d
  have inside : x ∈ interior U := by rwa [openU.interior_eq]
  have insideImage : f x ∈ interior V := by rwa [openV.interior_eq]
  have base : g (f x) = x := inverse.1 ⟨point, image⟩
  let h := fun k : Y => g (f x + k) - x
  let R := fun u : X => B.val (α u)
  have tends : Tendsto h (𝓝[admissibleIncrements V (f x)] 0) (𝓝 0) := by
    have translated : Tendsto (fun k => f x + k) (𝓝 0) (𝓝 (f x)) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := f x)).add
        (show Tendsto (fun k : Y => k) (𝓝 0) (𝓝 0) from tendsto_id)
    have limit := (inverseContinuous.tendsto.comp translated).sub_const x
    rw [base, sub_self] at limit
    exact limit.mono_left nhdsWithin_le_nhds
  -- Apply B to the expansion of k in terms of the inverse increment h.
  have equation (k : Y) (member : f x + k ∈ V) : B.val k = h k + R (h k) := by
    have shifted : x + h k = g (f x + k) := add_sub_cancel _ _
    have split := expansion.1 (h k) (by rw [shifted]; exact back member)
    rw [shifted, inverse.2 member, add_sub_cancel_left] at split
    calc
      B.val k = B.val ((differentialAt d).val (h k) + α (h k)) := congrArg B.val split
      _ = _ := by rw [map_add, inverseLinear.1 (h k)]
  have small : R =o[𝓝 0] (fun u => u) :=
    (linearImageBigO B α _).trans_isLittleO (remainderLittleONhds inside expansion)
  have along : (fun k => R (h k)) =o[𝓝[admissibleIncrements V (f x)] 0] h :=
    small.comp_tendsto tends
  -- For small k absorb the error, bounded by half the norm of h.
  have bound : h =O[𝓝[admissibleIncrements V (f x)] 0] (fun k => k) := by
    let M := (linearTransformationNorm B.val).toReal
    apply IsBigO.of_bound (2 * M)
    filter_upwards [along.bound (half_pos zero_lt_one), self_mem_nhdsWithin] with k error member
    have estimate : ‖B.val k‖ ≤ M * ‖k‖ :=
      formula_10_28 B.val ((finiteLinearNorm_iff_continuous B.val).mpr B.property) k
    have triangle : ‖h k‖ ≤ ‖B.val k‖ + ‖R (h k)‖ := by
      have inequality := norm_sub_le (B.val k) (R (h k))
      rwa [equation k member.2, add_sub_cancel_right, ← equation k member.2] at inequality
    linarith
  apply differentialOfExpansion (α := fun k => -R (h k)) insideImage
  refine ⟨?_, (along.trans_isBigO bound).neg_left⟩
  intro k member
  rw [base, equation k member]
  exact (add_neg_cancel_right (h k) _).symm

abbrev DifferentialOfInverseMapping := @p080_l17

end Zorich.MathematicalAnalysis2.Chapter10
