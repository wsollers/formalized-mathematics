import Wilansky.TopologyForAnalysis.Chapter10.Stone
import Wilansky.TopologyForAnalysis.Chapter08.Hemicompact
import Mathlib.Topology.Compactness.Paracompact

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter10
open Set Filter Topology TopologicalSpace Metric Chapter02 Chapter08
open scoped Function
variable {X ι : Type*}

def problem_10_2_120_def (fine coarse : Set (Set X)) :=
  ⋃₀ fine = univ ∧ ⋃₀ coarse = univ ∧ ∀ U ∈ fine, ∃ V ∈ coarse, U ⊆ V
abbrev RefinesCover := @problem_10_2_120_def

theorem problem_10_2_120_cobase {fine coarse : Set (Set X)} (covers : ⋃₀ fine = univ)
    (cofinal : Cobase fine coarse) : RefinesCover fine coarse := by
  refine ⟨covers,eq_univ_of_forall fun x => ?_,cofinal.2⟩
  obtain ⟨U,basic,hit⟩ := mem_sUnion.mp (show x ∈ ⋃₀ fine by rw [covers]; trivial)
  obtain ⟨V,member,within⟩ := cofinal.2 _ basic
  exact mem_sUnion.mpr ⟨V,member,within hit⟩
abbrev CoverRefinesCobase := @problem_10_2_120_cobase

theorem problem_10_2_120 : ∃ fine coarse : Set (Set Bool), RefinesCover fine coarse ∧
    IsTopologicalBasis coarse ∧ ¬ IsTopologicalBasis fine := by
  refine ⟨{univ},univ,⟨sUnion_singleton _,eq_univ_of_forall fun x =>
    mem_sUnion.mpr ⟨univ,trivial,mem_univ x⟩,fun U _ => ⟨U,trivial,Subset.rfl⟩⟩,
    isTopologicalBasis_of_isOpen_of_nhds (fun _ _ => isOpen_discrete _)
      (fun _ U hit _ => ⟨U,trivial,hit,Subset.rfl⟩),?_⟩
  intro generates
  obtain ⟨V,member,_,inside⟩ := generates.mem_nhds_iff.mp
    ((isOpen_discrete ({true} : Set Bool)).mem_nhds (mem_singleton true))
  rw [mem_singleton_iff.mp member] at inside
  exact Bool.false_ne_true (inside (mem_univ false))
abbrev OpenRefinementCanLoseBasisProperty := problem_10_2_120

theorem problem_10_2_120_hint :
    let family := range fun a : ℝ => Ioo a (a+1)
    RefinesCover family {U | IsOpen U} ∧ ¬ IsTopologicalBasis family := by
  intro family
  refine ⟨⟨eq_univ_of_forall ?_,eq_univ_of_forall ?_,?_⟩,?_⟩
  · intro x
    exact mem_sUnion.mpr ⟨_,mem_range_self (x-1/2),by constructor <;> linarith⟩
  · intro x
    exact mem_sUnion.mpr ⟨univ,show IsOpen (univ : Set ℝ) from isOpen_univ,mem_univ x⟩
  · rintro _ ⟨a,rfl⟩
    exact ⟨Ioo a (a+1),show IsOpen (Ioo a (a+1)) from isOpen_Ioo,Subset.rfl⟩
  · intro generates
    obtain ⟨_,⟨a,rfl⟩,_,within⟩ := generates.exists_subset_of_mem_open
      (show (0 : ℝ) ∈ Ioo (-1/4) (1/4) by norm_num) isOpen_Ioo
    have first := within (show a+1/8 ∈ Ioo a (a+1) by constructor <;> linarith)
    have last := within (show a+7/8 ∈ Ioo a (a+1) by constructor <;> linarith)
    linarith [first.1,last.2]
abbrev UnitIntervalsRefineAllOpensButMissSmallWindows := problem_10_2_120_hint

section MetricRefinement
variable [PseudoMetricSpace X]

theorem problem_10_2_121_local (layers : ℕ → Set (Set X))
    (refines : ∀ n, RefinesCover (layers n) (range fun x : X => ball x (reciprocal n)))
    (x : X) (N : Set X) (near : N ∈ 𝓝 x) : ∃ V ∈ ⋃ n, layers n, x ∈ V ∧ V ⊆ N := by
  obtain ⟨radius,positive,inside⟩ := Metric.mem_nhds_iff.mp near
  obtain ⟨n,small⟩ := smallReciprocal (half_pos positive)
  obtain ⟨V,basic,hit⟩ := mem_sUnion.mp (show x ∈ ⋃₀ layers n by rw [(refines n).1]; trivial)
  obtain ⟨_,⟨center,rfl⟩,smaller⟩ := (refines n).2.2 V basic
  refine ⟨V,mem_iUnion.mpr ⟨n,basic⟩,hit,fun y member => inside (mem_ball.mpr ?_)⟩
  linarith [mem_ball.mp (smaller member),mem_ball.mp (smaller hit),
    dist_triangle y center x,dist_comm center x]
abbrev BallRefinementsGivePointwiseSubsets := @problem_10_2_121_local

-- The members of each refinement are open because of Errata Wilansky-071.
theorem problem_10_2_121_corrected (layers : ℕ → Set (Set X))
    (refines : ∀ n, RefinesCover (layers n) (range fun x : X => ball x (reciprocal n)))
    (opened : ∀ n, ∀ V ∈ layers n, IsOpen V) : IsTopologicalBasis (⋃ n, layers n) := by
  apply isTopologicalBasis_of_isOpen_of_nhds
  · intro V member
    obtain ⟨n,basic⟩ := mem_iUnion.mp member
    exact opened n V basic
  · exact fun x U hit openU => problem_10_2_121_local layers refines x U (openU.mem_nhds hit)
abbrev OpenBallRefinementsGenerateTopology := @problem_10_2_121_corrected
end MetricRefinement

theorem problem_10_2_121_counterexample : ∃ layers : ℕ → Set (Set ℝ),
    (∀ n, RefinesCover (layers n) (range fun x : ℝ => ball x (reciprocal n))) ∧
    ¬ IsTopologicalBasis (⋃ n, layers n) := by
  refine ⟨fun _ => range fun x : ℝ => ({x} : Set ℝ),fun n => ⟨?_,?_,?_⟩,?_⟩
  · exact eq_univ_of_forall fun x => mem_sUnion.mpr ⟨_,mem_range_self x,rfl⟩
  · exact eq_univ_of_forall fun x => mem_sUnion.mpr
      ⟨_,mem_range_self x,mem_ball_self (reciprocalPositive n)⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,mem_range_self x,singleton_subset_iff.mpr (mem_ball_self (reciprocalPositive n))⟩
  · exact fun basis => not_isOpen_singleton (0 : ℝ)
      (basis.isOpen (mem_iUnion.mpr ⟨0,mem_range_self _⟩))
abbrev SingletonBallRefinementsAreNotOpenBases := problem_10_2_121_counterexample

def problem_10_2_122_def (X : Type*) [TopologicalSpace X] :=
  RegularSpace X ∧ ParacompactSpace X
abbrev RegularParacompact := problem_10_2_122_def

variable [TopologicalSpace X]

theorem problem_10_2_122 [CompactSpace X] [RegularSpace X] : RegularParacompact X :=
  ⟨inferInstance,inferInstance⟩
abbrev CompactRegularParacompact := @problem_10_2_122

theorem problem_10_2_123 {U : ι → Set X} (cover : ⋃ i, U i = univ)
    (apart : Pairwise (Disjoint on U)) (clopen : ∀ i, IsClopen (U i))
    (pieces : ∀ i, RegularParacompact (U i)) : RegularParacompact X := by
  haveI : ∀ i, RegularSpace (U i) := fun i => (pieces i).1
  haveI : ∀ i, ParacompactSpace (U i) := fun i => (pieces i).2
  constructor
  · apply RegularSpace.of_exists_mem_nhds_isClosed_subset
    intro x N near
    obtain ⟨i,hit⟩ := iUnion_eq_univ_iff.mp cover x
    let y : U i := ⟨x,hit⟩
    obtain ⟨F,around,closed,inside⟩ := exists_mem_nhds_isClosed_subset
      (continuous_subtype_val.continuousAt (x := y) near)
    exact ⟨_,(clopen i).2.isOpenMap_subtype_val.image_mem_nhds around,
      (clopen i).1.isClosedMap_subtype_val _ closed,image_subset_iff.mpr inside⟩
  · constructor
    intro α original opened covers
    have restrictCover (i : ι) : ⋃ a, (Subtype.val : U i → X) ⁻¹' original a = univ := by
      rw [← preimage_iUnion,covers,preimage_univ]
    choose localCover localOpen localCovers finite refines using fun i =>
      precise_refinement (fun a => (Subtype.val : U i → X) ⁻¹' original a)
        (fun a => (opened a).preimage continuous_subtype_val) (restrictCover i)
    let refined := fun a => ⋃ i, Subtype.val '' localCover i a
    refine ⟨α,refined,fun a => isOpen_iUnion fun i =>
      (clopen i).2.isOpenMap_subtype_val _ (localOpen i a),
      iUnion_eq_univ_iff.mpr ?_,?_,fun a => ⟨a,iUnion_subset fun i =>
        image_subset_iff.mpr (refines i a)⟩⟩
    · intro x
      obtain ⟨i,hit⟩ := iUnion_eq_univ_iff.mp cover x
      obtain ⟨a,inside⟩ := iUnion_eq_univ_iff.mp (localCovers i) ⟨x,hit⟩
      exact ⟨a,mem_iUnion.mpr ⟨i,⟨x,hit⟩,inside,rfl⟩⟩
    · intro x
      obtain ⟨i,hit⟩ := iUnion_eq_univ_iff.mp cover x
      obtain ⟨N,near,few⟩ := finite i ⟨x,hit⟩
      refine ⟨_,(clopen i).2.isOpenMap_subtype_val.image_mem_nhds near,few.subset ?_⟩
      rintro a ⟨_,member,y,inside,rfl⟩
      obtain ⟨j,z,inPiece,same⟩ := mem_iUnion.mp member
      have equal : j = i := Classical.byContradiction fun different =>
        disjoint_left.mp (apart different) (same ▸ z.property) y.property
      subst j
      exact ⟨y,Subtype.ext same ▸ inPiece,inside⟩
abbrev ClopenSumOfParacompactSpaces := @problem_10_2_123

theorem problem_10_2_123_discrete [DiscreteTopology X] : RegularParacompact X := by
  refine problem_10_2_123 (U := fun x : X => {x})
    (iUnion_eq_univ_iff.mpr fun x => ⟨x,rfl⟩) (fun _ _ ne => disjoint_singleton.mpr ne)
    (fun _ => ⟨isClosed_discrete _,isOpen_discrete _⟩) (fun _ => problem_10_2_122)
abbrev DiscreteSpacesParacompact := @problem_10_2_123_discrete

theorem problem_10_2_124 (para : RegularParacompact X) {S : Set X} (closed : IsClosed S) :
    RegularParacompact S := by
  obtain ⟨regular,refinement⟩ := para
  exact ⟨inferInstance,closed.isClosedEmbedding_subtypeVal.paracompactSpace⟩
abbrev ParacompactClosedSubspaces := @problem_10_2_124

theorem problem_10_2_125 (para : RegularParacompact X) (U : ι → Set X)
    (opened : ∀ i, IsOpen (U i)) (cover : ⋃ i, U i = univ) :
    ∃ F : X → Set X, (∀ x, IsClosed (F x)) ∧ (⋃ x, F x) = univ ∧
      LocallyFinite F ∧ ∀ x, ∃ i, F x ⊆ U i := by
  obtain ⟨regular,refinement⟩ := para
  choose index hits using iUnion_eq_univ_iff.mp cover
  choose W near closed inside using fun x =>
    exists_mem_nhds_isClosed_subset ((opened _).mem_nhds (hits x))
  obtain ⟨V,_,covers,finite,smaller⟩ := precise_refinement (fun x => interior (W x))
    (fun _ => isOpen_interior) (iUnion_eq_univ_iff.mpr fun x =>
      ⟨x,mem_interior_iff_mem_nhds.mpr (near x)⟩)
  refine ⟨_,fun _ => isClosed_closure,?_,finite.closure,fun x =>
    ⟨index x,(closure_minimal ((smaller x).trans interior_subset) (closed x)).trans (inside x)⟩⟩
  rw [← finite.closure_iUnion,covers,closure_univ]
abbrev LocallyFiniteClosedRefinement := @problem_10_2_125

end Wilansky.TopologyForAnalysis.Chapter10
