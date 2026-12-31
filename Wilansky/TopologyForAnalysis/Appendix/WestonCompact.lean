import Wilansky.TopologyForAnalysis.Chapter02.Condensation
import Wilansky.TopologyForAnalysis.Chapter05.CompactFilters
import Wilansky.TopologyForAnalysis.Chapter07.Weston

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Topology Chapter05 Chapter07

theorem p373_l36 {X : Type*} [t : TopologicalSpace X] (maximal : WestonMaximal t)
    (crowded : ∀ x : X, ¬ IsOpen {x}) : Pseudofinite X := by
  have closed (S : Set X) (empty : interior S = ∅) : IsClosed S := by
    have dense := interior_eq_empty_iff_dense_compl.mp empty
    exact isOpen_compl_iff.mp (problem_7_3_215_a.mp maximal Sᶜ (by simp [dense.closure_eq]))
  haveI : T1Space X := by
    constructor
    intro x
    apply closed
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    have same : y = x := mem_singleton_iff.mp (interior_subset hy)
    subst y
    have whole : interior ({x} : Set X) = {x} :=
      Subset.antisymm interior_subset (singleton_subset_iff.mpr hy)
    exact crowded x (by rw [← whole]; exact isOpen_interior)
  intro K compact
  have large (S : Set X) (inside : S ⊆ K) (infinite : S.Infinite) :
      (interior S).Nonempty := by
    by_contra empty
    have none := not_nonempty_iff_eq_empty.mp empty
    apply infinite
    apply (compact.of_isClosed_subset (closed S none) inside).finite
    apply isDiscrete_iff_forall_mem_exists_isClosed.mpr
    intro T sub
    exact ⟨T,closed T (eq_empty_of_subset_empty ((interior_mono sub).trans none.le)),
      inter_eq_self_of_subset_left sub⟩
  by_contra infinite
  -- On this nonempty open subspace the sets with interior would be
  -- precisely the infinite ones, which the column argument rules out.
  let U := interior K
  have openU : IsOpen U := isOpen_interior
  haveI : Nonempty U := (large K Subset.rfl infinite).to_subtype
  apply Chapter02.problem_2_5_202_corrected (X := U)
  intro S
  constructor
  · rintro ⟨x,hx⟩ finite
    have isolated : IsOpen ({x} : Set U) := by
      have same : interior S \ (S \ {x}) = {x} := by
        refine Subset.antisymm ?_ ?_
        · intro y hy
          by_contra different
          exact hy.2 ⟨interior_subset hy.1,different⟩
        · exact singleton_subset_iff.mpr ⟨hx,fun h => h.2 rfl⟩
      rw [← same]
      exact isOpen_interior.sdiff finite.sdiff.isClosed
    exact crowded x.val (by simpa using openU.isOpenMap_subtype_val _ isolated)
  intro many
  have inside : (Subtype.val : U → X) '' S ⊆ K := by
    rintro _ ⟨x,_,rfl⟩
    exact interior_subset x.property
  have imageLarge : ((Subtype.val : U → X) '' S).Infinite := by
    intro small
    exact many ((small.preimage Subtype.val_injective.injOn).subset (subset_preimage_image _ _))
  obtain ⟨y,hy⟩ := large _ inside imageLarge
  obtain ⟨x,_,rfl⟩ := interior_subset hy
  have back : (Subtype.val : U → X) ⁻¹' interior (Subtype.val '' S) ⊆ S := by
    intro z hz
    obtain ⟨w,hw,equal⟩ := interior_subset (show z.val ∈ interior (Subtype.val '' S) from hz)
    exact Subtype.val_injective equal ▸ hw
  exact ⟨x,interior_maximal back (isOpen_interior.preimage continuous_subtype_val) hy⟩
abbrev CrowdedWestonMaximalSpacesPseudofinite := @p373_l36

end Wilansky.TopologyForAnalysis.Appendix
