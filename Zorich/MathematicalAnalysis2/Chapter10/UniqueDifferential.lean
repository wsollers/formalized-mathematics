import Zorich.MathematicalAnalysis2.Chapter10.DifferentialAtPoint
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

namespace Zorich.MathematicalAnalysis2.Chapter10
open Asymptotics Filter Topology

variable {K : Type*} [RCLike K] {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  {E : Set X} {f : X → Y} {x : X} {L₁ L₂ : continuousLinearSubspace K X Y}
  {α₁ α₂ : X → Y}

-- PDF 78:29–41. Write down both remainders for the same increment.
theorem formula_10_32 (first : formula_10_31 E f x L₁ α₁)
    (second : formula_10_31 E f x L₂ α₂) (h : X) (inside : x + h ∈ E) :
    f (x + h) - f x - L₁.val h = α₁ h ∧ f (x + h) - f x - L₂.val h = α₂ h := by
  constructor
  · rw [first.1 h inside, add_sub_cancel_left]
  rw [second.1 h inside, add_sub_cancel_left]

-- PDF 78:42–47. With L = L₂ − L₁ and α = α₂ − α₁ as printed,
-- subtracting the second equation from the first gives L h = −α h.
-- The minus sign disappears in the norm used on the next page.
theorem p078_l44_subtraction (first : formula_10_31 E f x L₁ α₁)
    (second : formula_10_31 E f x L₂ α₂) (h : X) (inside : x + h ∈ E) :
    (L₂.val - L₁.val) h = -(α₂ h - α₁ h) := by
  obtain ⟨one, two⟩ := formula_10_32 first second h inside
  rw [← one, ← two, LinearMap.sub_apply]
  abel

-- Fix h ≠ 0. For small nonzero t, the interior-point condition
-- ensures that x + t h remains in E.
private theorem scaledIncrements (interiorPoint : x ∈ interior E) {h : X} (nonzero : h ≠ 0) :
    Tendsto (fun t : K => t • h) (𝓝[≠] 0) (𝓝[admissibleIncrements E x] 0) := by
  have scaled : Tendsto (fun t : K => t • h) (𝓝[≠] 0) (𝓝 0) := by
    have cont : Continuous (fun t : K => t • h) := continuous_id.smul continuous_const
    simpa only [zero_smul] using cont.continuousWithinAt (x := 0) (s := {0}ᶜ) |>.tendsto
  have translated : Tendsto (fun t : K => x + t • h) (𝓝[≠] 0) (𝓝 x) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := x)).add scaled
  refine tendsto_nhdsWithin_iff.mpr ⟨scaled, ?_⟩
  filter_upwards [self_mem_nhdsWithin, translated.eventually (mem_interior_iff_mem_nhds.mp
    interiorPoint)] with t away inside
  exact ⟨smul_ne_zero (show t ≠ 0 from away) nonzero, inside⟩

-- PDF 79:3–11. Divide by the absolute value of the auxiliary scalar.
-- The resulting expression has constant value ‖L h‖ and limit zero.
private theorem differentialDifferenceZero (interiorPoint : x ∈ interior E)
    (first : formula_10_31 E f x L₁ α₁) (second : formula_10_31 E f x L₂ α₂)
    (h : X) : (L₂.val - L₁.val) h = 0 := by
  by_cases zero : h = 0
  · rw [zero, map_zero]
  let L := L₂.val - L₁.val
  let α := fun u => α₂ u - α₁ u
  have small : α =o[𝓝[admissibleIncrements E x] 0] (fun u => u) := second.2.sub first.2
  have along := scaledIncrements (K := K) interiorPoint zero
  have ratio := ((p078_l49 E x α).mp small).comp along
  have product : Tendsto (fun t : K => ‖α (t • h)‖ * ‖t • h‖⁻¹ * ‖h‖) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using ratio.mul_const ‖h‖
  have constant : Tendsto (fun _ : K => ‖L h‖) (𝓝[≠] 0) (𝓝 0) := by
    apply product.congr'
    filter_upwards [self_mem_nhdsWithin, eventually_mem_of_tendsto_nhdsWithin along]
      with t away inside
    have scalar : ‖t‖ ≠ 0 := norm_ne_zero_iff.mpr (show t ≠ 0 from away)
    have length : ‖h‖ ≠ 0 := norm_ne_zero_iff.mpr zero
    have same : ‖L (t • h)‖ = ‖α (t • h)‖ := by
      change ‖(L₂.val - L₁.val) (t • h)‖ = ‖α₂ (t • h) - α₁ (t • h)‖
      rw [p078_l44_subtraction first second _ inside.2, norm_neg]
    rw [← same, map_smul, norm_smul, norm_smul]
    field_simp
  exact norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds constant)

theorem proposition_10_3_1 (differentiable : definition_10_3_1 E f x K) :
    ∃! L : continuousLinearSubspace K X Y, definition_10_3_2 E f x L := by
  obtain ⟨interiorPoint, L, α, expansion⟩ := differentiable
  refine ⟨L, ⟨interiorPoint, α, expansion⟩, ?_⟩
  rintro M ⟨_, β, competing⟩
  apply Subtype.ext
  apply LinearMap.ext
  intro h
  exact sub_eq_zero.mp (differentialDifferenceZero interiorPoint expansion competing h)

-- The displayed equality at PDF 78:44 does hold under the full
-- hypotheses, since both differences have now been shown to vanish.
theorem p078_l44 (interiorPoint : x ∈ interior E) (first : formula_10_31 E f x L₁ α₁)
    (second : formula_10_31 E f x L₂ α₂) (h : X) (inside : x + h ∈ E) :
    (L₂.val - L₁.val) h = α₂ h - α₁ h := by
  have zero := differentialDifferenceZero interiorPoint first second h
  have signed := p078_l44_subtraction first second h inside
  rw [zero, eq_comm, neg_eq_zero] at signed
  exact zero.trans signed.symm

abbrev TwoRemainderEquations := @formula_10_32
abbrev SignedRemainderDifference := @p078_l44_subtraction
abbrev UniqueDifferentialAtInteriorPoint := @proposition_10_3_1
abbrev RemainderDifferenceAfterUniqueness := @p078_l44

end Zorich.MathematicalAnalysis2.Chapter10
