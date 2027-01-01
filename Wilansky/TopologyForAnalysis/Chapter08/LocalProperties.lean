import Wilansky.TopologyForAnalysis.Chapter08.CompactTests
import Wilansky.TopologyForAnalysis.Chapter05.CompactRefinements
import Mathlib.Topology.Connected.LocallyConnected

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Topology Filter OnePoint Chapter05
variable {X : Type*} [TopologicalSpace X]

theorem problem_8_1_123 [RegularSpace X] :
    LocallyCompactSpace X ↔ ∀ S : Set X, IsCompact S →
      ∃ K : Set X, IsCompact K ∧ S ⊆ interior K := by
  refine ⟨fun _ _ compact => exists_compact_superset compact,fun larger => ?_⟩
  apply (p104_l42 X (.inr inferInstance)).1.mpr
  constructor
  intro x
  obtain ⟨K,compact,contains⟩ := larger {x} isCompact_singleton
  exact ⟨K,compact,mem_interior_iff_mem_nhds.mp (contains rfl)⟩
abbrev EnlargeCompactSetsIntoCompactInteriors := @problem_8_1_123

abbrev problem_8_1_126_a := WeaklyLocallyCompactSpace
abbrev HasCompactNeighborhoods := problem_8_1_126_a
def problem_8_1_126_b (X : Type*) [TopologicalSpace X] := ∀ x : X, ∀ N ∈ 𝓝 x,
  ∃ K ∈ 𝓝 x, K ⊆ N ∧ IsCompact K ∧ IsClosed K
abbrev HasClosedCompactBases := problem_8_1_126_b
def problem_8_1_126_c (X : Type*) [TopologicalSpace X] := ∀ x : X, ∀ N ∈ 𝓝 x,
  ∃ U ∈ 𝓝 x, U ⊆ N ∧ IsCompact (closure U)
abbrev HasRelativelyCompactBases := problem_8_1_126_c

theorem problem_8_1_126_equiv (separated : T2Space X ∨ RegularSpace X) :
    (HasCompactNeighborhoods X ↔ LocallyCompactSpace X) ∧
    (HasClosedCompactBases X ↔ LocallyCompactSpace X) ∧
    (HasRelativelyCompactBases X ↔ LocallyCompactSpace X) := by
  haveI : R1Space X := by rcases separated with hausdorff | regular <;> infer_instance
  have criterion := (p104_l42 X separated).1
  refine ⟨criterion.symm,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro basis
    constructor
    intro x N near
    obtain ⟨K,around,inside,compact,_⟩ := basis x N near
    exact ⟨K,around,inside,compact⟩
  · intro localSpace x N near
    obtain ⟨K,⟨around,compact,closed⟩,inside⟩ :=
      (isCompact_isClosed_basis_nhds x).mem_iff.mp near
    exact ⟨K,around,inside,compact,closed⟩
  · intro basis
    apply criterion.mpr
    constructor
    intro x
    obtain ⟨U,around,_,compact⟩ := basis x _ univ_mem
    exact ⟨_,compact,mem_of_superset around subset_closure⟩
  · intro localSpace x N near
    obtain ⟨K,around,inside,compact⟩ := local_compact_nhds near
    exact ⟨K,around,inside,compact.closure⟩
abbrev CompareLocalCompactnessConditions := @problem_8_1_126_equiv

theorem problem_8_1_126_rationals : HasCompactNeighborhoods (OnePoint RationalCopy) ∧
    ¬ HasClosedCompactBases (OnePoint RationalCopy) ∧
    HasRelativelyCompactBases (OnePoint RationalCopy) := by
  refine ⟨inferInstance,fun basis => ?_,fun _ N near => ⟨N,near,Subset.rfl,isClosed_closure.isCompact⟩⟩
  apply problem_8_1_6.2
  constructor
  intro x N near
  obtain ⟨K,around,inside,compact,_⟩ := basis x N near
  exact ⟨K,around,inside,compact⟩
abbrev RationalExtensionHasAAndCButNotB := problem_8_1_126_rationals

open Chapter03 in
theorem problem_8_1_126_duplicate [CompactSpace X] [T2Space X] (x : X)
    (nonisolated : ¬ IsOpen ({x} : Set X)) :
    letI := DuplicatedPointTopology x
    HasCompactNeighborhoods (Option X) ∧ ¬ HasClosedCompactBases (Option X) ∧
      HasRelativelyCompactBases (Option X) := by
  letI := DuplicatedPointTopology x
  haveI := (problem_5_4_115_b x nonisolated).1
  have regular : Continuous (Option.some : X → Option X) := by
    apply continuous_def.mpr
    rintro U ⟨V,opened,includes,_,returns⟩
    by_cases original : Option.some x ∈ U
    · have equality : Option.some ⁻¹' U = V := Subset.antisymm (fun y hit => includes y hit)
        (fun y member => by
          by_cases same : y = x
          · subst y; exact original
          exact returns y member same)
      rwa [equality]
    · have equality : Option.some ⁻¹' U = V \ {x} := Subset.antisymm
        (fun y hit => ⟨includes y hit,fun equal => original ((show y = x from equal) ▸ hit)⟩)
        (fun y member => returns y member.1 member.2)
      rw [equality]; exact opened.sdiff isClosed_singleton
  haveI : CompactSpace (Option X) := by
    apply isCompact_univ_iff.mp
    rw [show (univ : Set (Option X)) = insert none (range Option.some) by
      ext p; cases p <;> simp]
    exact (isCompact_range regular).insert _
  refine ⟨inferInstance,fun basis => ?_,fun _ N near => ⟨N,near,Subset.rfl,isClosed_closure.isCompact⟩⟩
  obtain ⟨K,near,inside,_,closed⟩ := basis (Option.some x) _
    (isOpen_compl_singleton.mem_nhds (show Option.some x ≠ none by simp))
  obtain ⟨y,hit,away⟩ := problem_3_2_110_b x nonisolated isOpen_interior closed.isOpen_compl
    (mem_interior_iff_mem_nhds.mpr near) (fun member => inside member rfl)
  exact away (interior_subset hit)
abbrev DuplicatedCompactPointHasAAndCButNotB := @problem_8_1_126_duplicate

theorem problem_8_1_127_clopen :
    PreconnectedSpace (OnePoint X) ↔
      ∀ S : Set X, IsClopen S → IsCompact S → S = ∅ := by
  let includeX := ((↑) : X → OnePoint X)
  constructor
  · intro connected S clopen compact
    have both : IsClopen (includeX '' S) :=
      ⟨isClosed_image_coe.mpr ⟨clopen.1,compact⟩,isOpen_image_coe.mpr clopen.2⟩
    rcases isClopen_iff.mp both with empty | whole
    · exact image_eq_empty.mp empty
    · exact (infty_notMem_image_coe (whole.symm ▸ mem_univ ∞)).elim
  · intro criterion
    have empty {U : Set (OnePoint X)} (both : IsClopen U) (away : ∞ ∉ U) : U = ∅ := by
      obtain ⟨closed,compact⟩ := (isClosed_iff_of_notMem away).mp both.1
      have trace := criterion _ ⟨closed,both.2.preimage continuous_coe⟩ compact
      apply eq_empty_iff_forall_notMem.mpr
      intro p member
      obtain ⟨x,rfl⟩ := ne_infty_iff_exists.mp (show p ≠ ∞ from fun eq => away (eq ▸ member))
      exact eq_empty_iff_forall_notMem.mp trace x member
    apply preconnectedSpace_iff_clopen.mpr
    intro U both
    by_cases hit : ∞ ∈ U
    · exact .inr (compl_empty_iff.mp (empty both.compl (not_not.mpr hit)))
    · exact .inl (empty both hit)
abbrev ConnectedOnePointExactlyNoNonemptyCompactClopens := @problem_8_1_127_clopen

-- Compact subsets are closed because of Errata Wilansky-039.
theorem problem_8_1_127_corrected (kc : CompactSetsClosed X) :
    PreconnectedSpace (OnePoint X) ↔ ∀ S : Set X, IsOpen S → IsCompact S → S = ∅ :=
  problem_8_1_127_clopen.trans ⟨fun criterion S opened compact =>
    criterion S ⟨kc _ compact,opened⟩ compact,fun criterion S both => criterion S both.2⟩
abbrev ConnectedExtensionByCompactOpensInKC := @problem_8_1_127_corrected

theorem problem_8_1_128 [LocallyConnectedSpace X] :
    PreconnectedSpace (OnePoint X) ↔ ∀ x : X, ¬ IsCompact (connectedComponent x) := by
  rw [problem_8_1_127_clopen]
  constructor
  · intro criterion x compact
    exact eq_empty_iff_forall_notMem.mp (criterion _ isClopen_connectedComponent compact) x
      mem_connectedComponent
  · intro noCompact S clopen compact
    exact eq_empty_iff_forall_notMem.mpr fun x hit => noCompact x
      (compact.of_isClosed_subset isClosed_connectedComponent (clopen.connectedComponent_subset hit))
abbrev LocallyConnectedComponentTest := @problem_8_1_128

end Wilansky.TopologyForAnalysis.Chapter08
