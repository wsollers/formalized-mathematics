import Wilansky.TopologyForAnalysis.Chapter04.BoundedFunctions
import Wilansky.TopologyForAnalysis.Chapter10.Finiteness

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter14
open Set Topology Chapter04 Chapter10

private abbrev Faces := {s : Finset ℕ // s.Nonempty}

private def faceTopology : TopologicalSpace Faces where
  IsOpen U := IsLowerSet U
  isOpen_univ := fun _ _ _ _ => trivial
  isOpen_inter _ _ left right _ _ below hit := ⟨left below hit.1,right below hit.2⟩
  isOpen_sUnion := by
    rintro family opened _ _ below ⟨U,member,hit⟩
    exact ⟨U,member,opened U member below hit⟩

local instance : TopologicalSpace Faces := faceTopology

private def vertex (n : ℕ) : Faces := ⟨{n},n,Finset.mem_singleton_self n⟩

private theorem belowVertex {s : Faces} {n : ℕ} (below : s ≤ vertex n) : s = vertex n := by
  obtain ⟨k,hit⟩ := s.property
  have equal : k = n := Finset.mem_singleton.mp (below hit)
  exact Subtype.ext (le_antisymm below (Finset.singleton_subset_iff.mpr (equal ▸ hit)))

private theorem commonSpecialization (s t : Faces) : ∃ u : Faces, s ⤳ u ∧ t ⤳ u := by
  obtain ⟨n,hit⟩ := s.property
  let u : Faces := ⟨s.val ∪ t.val,n,Finset.mem_union_left _ hit⟩
  have specializes {v : Faces} (below : v ≤ u) : v ⤳ u :=
    specializes_iff_forall_open.mpr fun _ opened member => opened below member
  exact ⟨u,specializes (Finset.subset_union_left),specializes (Finset.subset_union_right)⟩

theorem example_14_7_3_normal_counterexample :
    ∃ (X : Type) (_ : TopologicalSpace X), NormalSpace X ∧ Pseudocompact X ∧
      ¬ finiteFamilyTest (@IsOpen X _) := by
  refine ⟨Faces,faceTopology,⟨?_⟩,?_,?_⟩
  · intro A B closedA closedB disjoint
    rcases A.eq_empty_or_nonempty with rfl | ⟨s,left⟩
    · exact ⟨∅,univ,isOpen_empty,isOpen_univ,Subset.rfl,subset_univ _,empty_disjoint _⟩
    rcases B.eq_empty_or_nonempty with rfl | ⟨t,right⟩
    · exact ⟨univ,∅,isOpen_univ,isOpen_empty,subset_univ _,Subset.rfl,disjoint_empty _⟩
    obtain ⟨u,first,second⟩ := commonSpecialization s t
    exact False.elim (disjoint_left.mp disjoint
      (specializes_iff_forall_closed.mp first A closedA left)
      (specializes_iff_forall_closed.mp second B closedB right))
  · intro f
    have same (s : Faces) : f s = f (vertex 0) := by
      obtain ⟨u,first,second⟩ := commonSpecialization s (vertex 0)
      exact (first.map f.continuous).eq.trans (second.map f.continuous).eq.symm
    exact ⟨⟨f (vertex 0),by rintro _ ⟨s,rfl⟩; exact (same s).le⟩,
      ⟨f (vertex 0),by rintro _ ⟨s,rfl⟩; exact (same s).ge⟩⟩
  let stars := fun n => ({vertex n} : Set Faces)
  have one : Function.Injective stars := fun _ _ same =>
    Finset.singleton_inj.mp (congrArg Subtype.val (singleton_injective same))
  have opened (n : ℕ) : IsOpen (stars n) := by
    change IsLowerSet {vertex n}
    rintro _ _ below rfl
    exact belowVertex below
  have finite : LocallyFinite stars := by
    intro s
    have lower : IsOpen (Iic s) := fun _ _ below member => below.trans member
    refine ⟨Iic s,lower.mem_nhds (mem_Iic.mpr le_rfl),s.val.finite_toSet.subset ?_⟩
    rintro n ⟨_,rfl,inside⟩
    exact inside (Finset.mem_singleton_self n)
  intro test
  apply infinite_range_of_injective one
  refine test _ (by rintro _ ⟨n,rfl⟩; exact opened n) finite.on_range ?_
  rintro _ ⟨m,rfl⟩ _ ⟨n,rfl⟩ different
  exact disjoint_singleton.mpr fun equal => different (congrArg (fun p => ({p} : Set Faces)) equal)
abbrev NormalPseudocompactWithLocallyFiniteOpenFamily := example_14_7_3_normal_counterexample -- 344:25-31 | Nonempty finite faces have a common specialization in pairs. Real tests are constant, yet the vertex singletons are disjoint locally finite opens.

end Wilansky.TopologyForAnalysis.Chapter14
