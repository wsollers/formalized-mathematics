import Zorich.MathematicalAnalysis2.Chapter10.LinearityOfDifferentiation
import Zorich.MathematicalAnalysis2.Chapter10.IntoProductNorm

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Asymptotics Filter Topology
open scoped ENNReal

variable {K : Type*} [RCLike K] {X : Type*} [NormedAddCommGroup X] [NormedSpace K X]
  {n : ℕ} {Y : Fin n → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace K (Y i)]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Set X} {x : X}

-- Assemble the component linear parts as in §10.2, Example 10.
def tupleOfLinearMaps (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (L : ∀ i, continuousLinearSubspace K X (Y i)) :
    continuousLinearSubspace K X (PiLp p Y) :=
  let tuple := LinearMap.pi fun i => (L i).val
  ⟨(WithLp.linearEquiv p K (∀ i, Y i)).symm.toLinearMap.comp tuple,
    (PiLp.continuous_toLp p Y).comp (continuous_pi fun i => (L i).property)⟩

-- A tuple of little-o remainders is little-o. Embed each remainder
-- on its axis, which preserves its norm, and use the finite sum (10.20).
omit [NormedSpace K X] in
include K in
private theorem tupleRemainder {α : ∀ i, X → Y i} {l : Filter X}
    (small : ∀ i, α i =o[l] (fun h => h)) :
    (fun h => WithLp.toLp p (fun i => α i h)) =o[l] (fun h => h) := by
  have axis (i : Fin n) : (fun h => PiLp.single p i (α i h)) =o[l] (fun h => h) := by
    apply IsLittleO.of_bound
    intro ε pos
    filter_upwards [(small i).bound pos] with h bound
    rwa [PiLp.norm_single]
  have sum := IsLittleO.sum (s := Finset.univ)
    (A := fun i h => PiLp.single p i (α i h)) (fun i _ => axis i)
  apply sum.congr_left
  intro h
  apply (WithLp.linearEquiv p K (∀ i, Y i)).injective
  rw [map_sum]
  exact (formula_10_20 (fun i => α i h)).symm

-- PDF 81:37–82:18. Apply (10.31) coordinate by coordinate in both
-- directions. The resulting tuple is the differential by uniqueness.
theorem example_10_3_4 (openU : IsOpen U) (point : x ∈ U) (f : X → PiLp p Y) (K : Type*)
    [RCLike K] [NormedSpace K X] [∀ i, NormedSpace K (Y i)] :
    (definition_10_3_1 U f x K ↔
      ∀ i, definition_10_3_1 U (fun u => f u i) x K) ∧
    ∀ (d : definition_10_3_1 U f x K)
      (components : ∀ i, definition_10_3_1 U (fun u => f u i) x K),
      differentialAt d = tupleOfLinearMaps p (fun i => differentialAt (components i)) := by
  have inside : x ∈ interior U := by rwa [openU.interior_eq]
  have assemble (components : ∀ i, definition_10_3_1 U (fun u => f u i) x K) :
      ∃ d : definition_10_3_1 U f x K,
        differentialAt d = tupleOfLinearMaps p (fun i => differentialAt (components i)) := by
    choose α expansion using fun i => (differentialAt_spec (components i)).2
    apply differentialOfExpansion (α := fun h => WithLp.toLp p (fun i => α i h)) inside
    refine ⟨?_, tupleRemainder (K := K) (fun i => (expansion i).2)⟩
    intro h member
    apply (WithLp.linearEquiv p K (∀ i, Y i)).injective
    exact funext fun i => (expansion i).1 h member
  constructor
  · constructor
    · intro d i
      obtain ⟨_, α, expansion⟩ := differentialAt_spec d
      let L := differentialAt d
      have continuous : Continuous (productComponent L.val i) :=
        (PiLp.continuous_apply p Y i).comp (show Continuous L.val from L.property)
      refine ⟨inside, ⟨productComponent L.val i, continuous⟩, fun h => α h i, ?_, ?_⟩
      · intro h member
        exact congrArg (fun v : PiLp p Y => v i) (expansion.1 h member)
      apply IsLittleO.of_bound
      intro ε pos
      filter_upwards [expansion.2.bound pos] with h bound
      exact (PiLp.norm_apply_le (α h) i).trans bound
    intro components
    obtain ⟨d, _⟩ := assemble components
    exact d
  intro d components
  obtain ⟨_, equality⟩ := assemble components
  exact equality

abbrev DifferentialOfProductMapping := @example_10_3_4

end
end Zorich.MathematicalAnalysis2.Chapter10
