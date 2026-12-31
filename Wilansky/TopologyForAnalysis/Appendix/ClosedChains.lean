import Wilansky.TopologyForAnalysis.Chapter08.AbsoluteClosedness
import Wilansky.TopologyForAnalysis.Chapter05.Compactness
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.Zorn

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology Chapter03 Chapter05 Chapter08
universe u
variable {X : Type u} [TopologicalSpace X]

namespace ClosedChains

-- Only the trace on F must be dense. We do not yet know that F and x
-- have disjoint neighborhoods.
private lemma denseTrace [T2Space X] {F : Set X} (absolute : AbsolutelyClosed.{u,u} F)
    {x : X} (outside : x ∉ F) :
    ∃ U : Set X, IsOpen U ∧ x ∉ closure U ∧ Dense (Subtype.val ⁻¹' U : Set F) := by
  have clusters := problem_8_3_206_cb (problem_8_3_206_ac absolute)
  let gap (U : Set X) := (closure (Subtype.val ⁻¹' U : Set F))ᶜ
  let B := {S : Set F | ∃ U : Set X, IsOpen U ∧ x ∉ closure U ∧ gap U = S}
  by_contra failure
  have base : IsFilterBase B := by
    refine ⟨⟨_,∅,isOpen_empty,by simp,rfl⟩,?_,?_⟩
    · rintro _ ⟨U,opened,miss,rfl⟩
      by_contra empty
      exact failure ⟨U,opened,miss,fun y => by
        by_contra away
        exact empty ⟨y,away⟩⟩
    · rintro _ ⟨U,first,missU,rfl⟩ _ ⟨V,second,missV,rfl⟩
      refine ⟨gap (U ∪ V),⟨_,first.union second,?_,rfl⟩,?_⟩
      · rw [closure_union]
        exact fun hit => hit.elim missU missV
      · simp only [gap,preimage_union,closure_union,compl_union,Subset.rfl]
  obtain ⟨y,cluster⟩ := clusters B base (by
    rintro _ ⟨U,_,_,rfl⟩
    exact isClosed_closure.isOpen_compl)
  obtain ⟨U,V,openU,openV,hy,hx,apart⟩ :=
    t2_separation (show y.val ≠ x from fun eq => outside (eq ▸ y.property))
  have miss : x ∉ closure U := by
    intro hit
    obtain ⟨z,hv,hu⟩ := mem_closure_iff.mp hit _ openV hx
    exact disjoint_left.mp apart hu hv
  obtain ⟨z,inside,excluded⟩ := mem_closure_iff.mp (cluster _ ⟨U,openU,miss,rfl⟩)
    _ (openU.preimage continuous_subtype_val) hy
  exact excluded (subset_closure inside)

-- Remove the largest member first. The intersection for the remaining
-- indices then meets that member, so its dense trace meets it too.
private lemma finiteMeet (D U : X → Set X) (inhabited : ∀ i, (D i).Nonempty)
    (total : ∀ i j, D i ⊆ D j ∨ D j ⊆ D i) (opened : ∀ i, IsOpen (U i))
    (dense : ∀ i, Dense (Subtype.val ⁻¹' U i : Set (D i))) (s : Finset X) :
    ∀ S : Set X, S.Nonempty → (∀ i ∈ s, D i ⊆ S) →
      ∃ y ∈ S, y ∈ ⋂ i ∈ s, U i := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro S nonempty contains
    rcases s.eq_empty_or_nonempty with rfl | present
    · obtain ⟨y,hy⟩ := nonempty
      exact ⟨y,hy,by simp⟩
    obtain ⟨i,hi,maximal⟩ := s.exists_maximalFor D present
    obtain ⟨y,hy,hit⟩ := ih (s.erase i) (Finset.erase_ssubset hi) (D i) (inhabited i)
      (fun j hj => (total i j).elim (maximal (Finset.mem_of_mem_erase hj)) id)
    have rest : IsOpen (⋂ j ∈ s.erase i, U j) :=
      isOpen_biInter_finset fun j _ => opened j
    obtain ⟨z,hz,member⟩ := mem_closure_iff.mp (dense i ⟨y,hy⟩)
      _ (rest.preimage continuous_subtype_val) hit
    refine ⟨z.val,contains i hi z.property,mem_iInter₂.mpr fun j hj => ?_⟩
    by_cases same : j = i
    · subst j; exact member
    exact mem_iInter₂.mp (show z.val ∈ ⋂ k ∈ s.erase i, U k from hz)
      j (Finset.mem_erase.mpr ⟨same,hj⟩)

private lemma chainPoint [Nonempty X] [T2Space X]
    (absolute : ∀ F : Set X, IsClosed F → AbsolutelyClosed.{u,u} F)
    {ι : Type*} (family : ι → Set X) (closed : ∀ i, IsClosed (family i))
    (inhabited : ∀ i, (family i).Nonempty)
    (total : ∀ i j, family i ⊆ family j ∨ family j ⊆ family i) :
    ∃ x, ∀ i, x ∈ family i := by
  by_contra! misses
  choose index missing using misses
  let D (x : X) := family (index x)
  choose U opened away dense using fun x =>
    denseTrace (absolute _ (closed (index x))) (missing x)
  let V (x : X) := (Subtype.val ⁻¹' U x : Set (univ : Set X))
  have finite : FiniteIntersectionProperty V := by
    intro s
    obtain ⟨y,hy,hit⟩ := finiteMeet D U (fun i => inhabited (index i))
      (fun i j => total (index i) (index j)) opened dense s univ univ_nonempty
      (fun _ _ => subset_univ _)
    exact ⟨⟨y,hy⟩,mem_iInter₂.mpr fun i hi => mem_iInter₂.mp hit i hi⟩
  have clusters := problem_8_3_206_cb (problem_8_3_206_ac (absolute _ isClosed_univ))
  obtain ⟨z,cluster⟩ := clusters _ (problem_5_4_8 finite) (by
    rintro _ ⟨s,rfl⟩
    exact isOpen_biInter_finset fun i _ => (opened i).preimage continuous_subtype_val)
  apply away z.val
  have adherent : z ∈ closure (V z.val) := by
    simpa using cluster _ (mem_range_self ({z.val} : Finset X))
  have sub : V z.val ⊆ Subtype.val ⁻¹' closure (U z.val) := preimage_mono subset_closure
  exact closure_minimal sub (isClosed_closure.preimage continuous_subtype_val) adherent

end ClosedChains

-- Table 3, Stone's criterion. Minimize a closed set still meeting every
-- closed filter member; intersecting with any such member preserves the test.
theorem p354_l61 (absolute : ∀ F : Set X, IsClosed F → AbsolutelyClosed.{u,u} F) :
    CompactSpace X := by
  haveI : T2Space (↥(univ : Set X)) := (absolute _ isClosed_univ).1
  haveI : T2Space X := (Homeomorph.Set.univ X).symm.isEmbedding.t2Space
  apply isCompact_univ_iff.mp
  intro f proper _
  obtain ⟨a,_⟩ := Filter.nonempty_of_mem (univ_mem : (univ : Set X) ∈ f)
  haveI : Nonempty X := ⟨a⟩
  let candidates := {K : Set X | IsClosed K ∧ ∀ A ∈ f, IsClosed A → (K ∩ A).Nonempty}
  have initial : univ ∈ candidates := by
    refine ⟨isClosed_univ,fun A member _ => ?_⟩
    rw [univ_inter]
    exact Filter.nonempty_of_mem member
  have bound : ∀ c ⊆ candidates, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ K ∈ candidates, ∀ S ∈ c, K ⊆ S := by
    intro c inside chain present
    refine ⟨⋂ S : c, S.val,⟨isClosed_iInter fun S => (inside S.property).1,?_⟩,
      fun S hS => iInter_subset (fun T : c => T.val) ⟨S,hS⟩⟩
    intro A member closed
    obtain ⟨x,all⟩ := ClosedChains.chainPoint absolute (fun S : c => S.val ∩ A)
      (fun S => (inside S.property).1.inter closed)
      (fun S => (inside S.property).2 A member closed) (by
        intro S T
        exact (chain.total S.property T.property).imp
          (fun h => inter_subset_inter_left _ h) (fun h => inter_subset_inter_left _ h))
    obtain ⟨S,hS⟩ := present
    exact ⟨x,mem_iInter.mpr fun T => (all T).1,(all ⟨S,hS⟩).2⟩
  obtain ⟨K,_,minimal⟩ := zorn_superset_nonempty candidates bound _ initial
  obtain ⟨x,hx,_⟩ := minimal.prop.2 univ univ_mem isClosed_univ
  refine ⟨x,mem_univ _,clusterPt_iff_forall_mem_closure.mpr fun A member => ?_⟩
  have smaller : K ∩ closure A ∈ candidates := by
    refine ⟨minimal.prop.1.inter isClosed_closure,fun B large closed => ?_⟩
    rw [inter_assoc]
    exact minimal.prop.2 _ (inter_mem (mem_of_superset member subset_closure) large)
      (isClosed_closure.inter closed)
  have below : K ⊆ K ∩ closure A := minimal.2 smaller inter_subset_left
  exact (below hx).2
abbrev AllClosedSubspacesAbsolutelyClosedImpliesCompact := @p354_l61

end Wilansky.TopologyForAnalysis.Appendix
