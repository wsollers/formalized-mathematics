import Halmos.NaiveSetTheory.Section15.Infinite
import Mathlib.Order.Zorn

/-! Chains and the principal-segment reduction for Zorn's lemma. -/
namespace Halmos.NaiveSetTheory.Section16
universe u
variable {α : Type u} [PartialOrder α]

abbrev definition_P070L012 (C : Set α) := IsChain (· ≤ ·) C
abbrev ChainInPoset := @definition_P070L012
theorem theorem_P070L018 (h : ∀ C : Set α, IsChain (· ≤ ·) C → BddAbove C) : Nonempty α :=
  let ⟨a,_⟩ := h ∅ IsChain.empty; ⟨a⟩
abbrev ChainUpperBoundHypothesisNonempty := @theorem_P070L018
abbrev definition_P071L013 (x : α) := Set.Iic x
abbrev PrincipalSegmentMap := @definition_P071L013
theorem theorem_P071L014 : Function.Injective (PrincipalSegmentMap : α → Set α) := Set.Iic_injective
abbrev PrincipalSegmentMapInjective := @theorem_P071L014
theorem theorem_P071L015 (x y : α) : PrincipalSegmentMap x ⊆ PrincipalSegmentMap y ↔ x ≤ y := Set.Iic_subset_Iic
abbrev PrincipalSegmentsReflectOrder := @theorem_P071L015
theorem prose_candidate_P071L016 (x : α) :
    IsMax x ↔ Maximal (· ∈ Set.range (PrincipalSegmentMap : α → Set α)) (PrincipalSegmentMap x) := by
  constructor
  · intro hx
    refine ⟨Set.mem_range_self _, ?_⟩
    rintro _ ⟨y,rfl⟩ hxy
    exact Set.Iic_subset_Iic.mpr (hx (Set.Iic_subset_Iic.mp hxy))
  · intro hx y hxy
    exact Set.Iic_subset_Iic.mp (hx.2 (Set.mem_range_self y) (Set.Iic_subset_Iic.mpr hxy))
abbrev PrincipalSegmentsTransferMaximality := @prose_candidate_P071L016
theorem theorem_P071L017 :
    (∀ C : Set α, IsChain (· ≤ ·) C → BddAbove C) ↔
    (∀ D : Set (Set α), D ⊆ Set.range (PrincipalSegmentMap : α → Set α) →
      IsChain (· ⊆ ·) D → ∃ U ∈ Set.range (PrincipalSegmentMap : α → Set α), ∀ A ∈ D, A ⊆ U) := by
  constructor
  · intro h D hD hc
    let C : Set α := {x | PrincipalSegmentMap x ∈ D}
    have hC : IsChain (· ≤ ·) C := by
      intro x hx y hy hne
      have hn : PrincipalSegmentMap x ≠ PrincipalSegmentMap y := fun he => hne (Set.Iic_injective he)
      exact (hc hx hy hn).imp Set.Iic_subset_Iic.mp Set.Iic_subset_Iic.mp
    obtain ⟨u,hu⟩ := h C hC
    refine ⟨PrincipalSegmentMap u,Set.mem_range_self _, ?_⟩
    intro A hA
    obtain ⟨x,rfl⟩ := hD hA
    exact Set.Iic_subset_Iic.mpr (hu hA)
  · intro h C hc
    let D := PrincipalSegmentMap '' C
    have hD : IsChain (· ⊆ ·) D := by
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hne
      have hn : x ≠ y := fun he => hne (congrArg PrincipalSegmentMap he)
      exact (hc hx hy hn).imp Set.Iic_subset_Iic.mpr Set.Iic_subset_Iic.mpr
    obtain ⟨U,⟨u,rfl⟩,hu⟩ := h D (Set.image_subset_range _ _) hD
    exact ⟨u,fun x hx => Set.Iic_subset_Iic.mp (hu _ ⟨x,hx,rfl⟩)⟩
abbrev PrincipalSegmentsTransferChainBounds := @theorem_P071L017
abbrev definition_P071L018 : Set (Set α) := {C | IsChain (· ≤ ·) C}
abbrev ChainsOfPoset := @definition_P071L018
theorem theorem_P071L019 : (ChainsOfPoset : Set (Set α)).Nonempty := ⟨∅,IsChain.empty⟩
abbrev ChainsCollectionNonempty := @theorem_P071L019
theorem theorem_P071L019O02 (h : ∀ C : Set α, IsChain (· ≤ ·) C → BddAbove C)
    (C : Set α) (hC : IsChain (· ≤ ·) C) : ∃ x, C ⊆ PrincipalSegmentMap x := h C hC
abbrev ChainBoundedByPrincipalSegment := @theorem_P071L019O02
theorem theorem_P071L021 (K : Set (Set α)) (hK : ∀ C ∈ K, IsChain (· ≤ ·) C)
    (hc : IsChain (· ⊆ ·) K) : IsChain (· ≤ ·) (⋃₀ K) := by
  intro x hx y hy hxy
  obtain ⟨A,hA,hx⟩ := Set.mem_sUnion.mp hx
  obtain ⟨B,hB,hy⟩ := Set.mem_sUnion.mp hy
  by_cases he : A = B
  · subst B; exact hK A hA hx hy hxy
  · rcases hc hA hB he with hab | hba
    · exact hK B hB (hab hx) hy hxy
    · exact hK A hA hx (hba hy) hxy
abbrev UnionOfInclusionChainOfChains := @theorem_P071L021
theorem theorem_P071L026 {A C : Set α} (h : A ⊆ C) (hc : IsChain (· ≤ ·) C) : IsChain (· ≤ ·) A := hc.mono h
abbrev SubsetOfChainIsChain := @theorem_P071L026
theorem theorem_P071L022 (C : Set α) (hC : IsMaxChain (· ≤ ·) C) {u : α} (hu : u ∈ upperBounds C) :
    u ∈ C ∧ IsMax u := by
  have hmem (v : α) (hv : v ∈ upperBounds C) : v ∈ C := by
    have he := hC.2 (hC.1.insert (fun x hx _ => Or.inr (hv hx))) (Set.subset_insert v C)
    exact he.symm ▸ Set.mem_insert v C
  refine ⟨hmem u hu, ?_⟩
  intro v huv
  exact hu (hmem v (fun x hx => (hu hx).trans huv))
abbrev MaximalChainYieldsMaximalElement := @theorem_P071L022

end Halmos.NaiveSetTheory.Section16
