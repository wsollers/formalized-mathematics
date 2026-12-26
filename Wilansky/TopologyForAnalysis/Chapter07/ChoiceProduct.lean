import Wilansky.TopologyForAnalysis.Chapter07.Products
import Wilansky.TopologyForAnalysis.Chapter05.CompactExamples

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter07
open Set Function Topology TopologicalSpace Chapter05
universe u
variable {I : Type u} {spaces : I → Type u}

private def originalCoordinate (i : I) : Set (∀ j, spaces j ⊕ Unit) :=
  eval i ⁻¹' range (Sum.inl : spaces i → spaces i ⊕ Unit)

theorem p155_l47 (inhabited : ∀ i, Nonempty (spaces i)) :
    FiniteIntersectionProperty (originalCoordinate (spaces := spaces)) := by
  classical
  intro indices
  induction indices using Finset.induction_on with
  | empty => exact ⟨fun _ => Sum.inr (), by simp⟩
  | @insert i indices fresh previous =>
    obtain ⟨point, selected⟩ := previous
    obtain ⟨x⟩ := inhabited i
    refine ⟨update point i (Sum.inl x), mem_iInter₂.2 ?_⟩
    intro j member
    rcases Finset.mem_insert.1 member with rfl | belongs
    · exact ⟨x, (update_self j (Sum.inl x) point).symm⟩
    · change update point i (Sum.inl x) j ∈ range _
      rw [update_of_ne (show j ≠ i from fun same => fresh (same ▸ belongs))]
      exact mem_iInter₂.1 selected j belongs
abbrev FiniteOriginalCoordinateConditions := @p155_l47

theorem example_7_4_3 (inhabited : ∀ i, Nonempty (spaces i)) :
    Nonempty (∀ i, spaces i) := by
  letI : ∀ i, TopologicalSpace (spaces i) := fun _ => .cofinite
  haveI : ∀ i, CompactSpace (spaces i) := fun i =>
    isCompact_univ_iff.1 (problem_5_4_14 (univ : Set (spaces i)))
  haveI : CompactSpace (∀ i, spaces i ⊕ Unit) := theorem_7_4_1
  obtain ⟨point, member⟩ := theorem_5_4_3_a.1
    (inferInstance : CompactSpace (∀ i, spaces i ⊕ Unit)) originalCoordinate
    (fun i => isClosed_range_inl.preimage (continuous_apply i)) (p155_l47 inhabited)
  have original (i : I) : point i ∈ range (Sum.inl : spaces i → spaces i ⊕ Unit) :=
    mem_iInter.1 member i
  let extract (i : I) (y : spaces i ⊕ Unit)
      (belongs : y ∈ range (Sum.inl : spaces i → spaces i ⊕ Unit)) : spaces i :=
    match y with
    | .inl x => x
    | .inr _ => False.elim (by obtain ⟨x, impossible⟩ := belongs; cases impossible)
  exact ⟨fun i => extract i (point i) (original i)⟩
abbrev ChoiceThroughCompactAugmentedProduct := @example_7_4_3

end Wilansky.TopologyForAnalysis.Chapter07
