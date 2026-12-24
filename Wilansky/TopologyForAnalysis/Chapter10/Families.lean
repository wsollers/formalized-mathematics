import Wilansky.TopologyForAnalysis.Chapter07.Countable
import Mathlib.Topology.Compactness.LocallyFinite
import Mathlib.Topology.Compactness.CompactlyCoherentSpace

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter10
open Set Topology TopologicalSpace Filter Chapter07
open scoped Function
variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def p210_l09 (x : X) (family : ι → Set X) :=
  ∀ U ∈ 𝓝 x, {i | (family i ∩ U).Nonempty}.Infinite
abbrev FamilyAccumulation := @p210_l09

abbrev p210_l25 := @LocallyFinite
abbrev LocallyFiniteFamily := @p210_l25

theorem p210_l26 (family : ι → Set X) :
    LocallyFinite family ↔ ∀ x, ¬ FamilyAccumulation x family := by
  constructor
  · intro locallyFinite x accumulates
    obtain ⟨U, near, finite⟩ := locallyFinite x
    exact accumulates U near finite
  · intro noAccumulation x
    by_contra missing
    exact noAccumulation x (fun U near finite => missing ⟨U, near, finite⟩)
abbrev LocalFinitenessExcludesFamilyAccumulation := @p210_l26

theorem example_10_2_2_union (S : Set X) : (⋃ x : S, ({x.val} : Set X)) = S := by
  ext; simp
abbrev UnionOfSingletonFamily := @example_10_2_2_union

theorem example_10_2_2 (S : Set X) (x : X) :
    FamilyAccumulation x (fun y : S => ({y.val} : Set X)) ↔ OmegaAccumulation x S := by
  have trace (U : Set X) :
      Subtype.val '' {y : S | (({y.val} : Set X) ∩ U).Nonempty} = U ∩ S := by
    ext; simp [and_comm]
  unfold FamilyAccumulation p210_l09 OmegaAccumulation Chapter07.p141_l27
  exact forall_congr' fun U => forall_congr' fun _ => by
    rw [← trace U, infinite_image_iff Subtype.val_injective.injOn]
abbrev SingletonFamilyAccumulationTest := @example_10_2_2

theorem example_10_2_4_finite [Finite ι] (family : ι → Set X) :
    LocallyFinite family := locallyFinite_of_finite _
abbrev FiniteFamiliesLocallyFinite := @example_10_2_4_finite

theorem example_10_2_4_union [Finite ι] {blocks : ι → Set (Set X)}
    (finite : ∀ i, LocallyFinite (Subtype.val : blocks i → Set X)) :
    LocallyFinite (Subtype.val : (⋃ i, blocks i) → Set X) := by
  intro x
  choose U near hits using fun i => finite i x
  refine ⟨⋂ i, U i, iInter_mem.mpr near, ?_⟩
  have total := finite_iUnion fun i => (hits i).image Subtype.val
  apply (total.preimage (Subtype.val_injective (p := (· ∈ ⋃ i, blocks i))).injOn).subset
  rintro V ⟨y,inside,nearby⟩
  obtain ⟨i, basic⟩ := mem_iUnion.mp V.property
  exact mem_iUnion.mpr ⟨i,⟨V.val,basic⟩,⟨y,inside,mem_iInter.mp nearby i⟩,rfl⟩
abbrev FiniteUnionLocallyFinite := @example_10_2_4_union

theorem example_10_2_4_insert {family : ι → Set X} (finite : LocallyFinite family)
    (V : Set X) : LocallyFinite (Option.elim' V family) := finite.option_elim' _
abbrev AdjoinOneMemberLocallyFinite := @example_10_2_4_insert

variable {family : ι → Set X}

theorem lemma_10_2_1 (finite : LocallyFinite family) :
    LocallyFinite (fun i => closure (family i)) := finite.closure
abbrev TermwiseClosureLocallyFinite := @lemma_10_2_1

theorem theorem_10_2_2 (finite : LocallyFinite family) :
    closure (⋃ i, family i) = ⋃ i, closure (family i) := finite.closure_iUnion
abbrev ClosureOfLocallyFiniteUnion := @theorem_10_2_2

theorem corollary_10_2_1 (finite : LocallyFinite family) (closed : ∀ i, IsClosed (family i)) :
    IsClosed (⋃ i, family i) := finite.isClosed_iUnion closed
abbrev LocallyFiniteClosedUnion := @corollary_10_2_1

theorem p211_l20 (cover : ⋃ i, family i = univ) (opened : ∀ i, IsOpen (family i))
    {f : X → Y} (pieces : ∀ i, ContinuousOn f (family i)) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨i,hit⟩ := iUnion_eq_univ_iff.mp cover x
  exact (pieces i).continuousAt ((opened i).mem_nhds hit)
abbrev ContinuousOnOpenCover := @p211_l20

theorem theorem_10_2_3 (finite : LocallyFinite family) (cover : ⋃ i, family i = univ)
    {f : X → Y} (pieces : ∀ i, ContinuousOn f (closure (family i))) : Continuous f :=
  finite.continuous' cover fun i x hit => (pieces i x hit).mono subset_closure
abbrev GlueAlongLocallyFiniteClosures := @theorem_10_2_3

theorem p211_l30 (finite : LocallyFinite family) (closed : ∀ i, IsClosed (family i)) (x : X) :
    ∃ N ∈ 𝓝 x, {i | (family i ∩ N).Nonempty}.Finite ∧
      ∀ i, (family i ∩ N).Nonempty → x ∈ family i := by
  refine ⟨_, finite.iInter_compl_mem_nhds closed x, (finite.point_finite x).subset ?_, ?_⟩
  all_goals
    rintro i ⟨y,hit,near⟩
    exact Classical.byContradiction fun missing => mem_iInter₂.mp near i missing hit
abbrev NeighborhoodMeetingOnlyIncidentClosedMembers := @p211_l30

theorem problem_10_2_114 (finite : LocallyFinite family) (covers : Dense (⋃ i, family i))
    {A : Set X} (closed : ∀ i, IsClosed (A ∩ closure (family i))) : IsClosed A := by
  have combined := (finite.closure.subset
    (fun i => inter_subset_right (s := A))).isClosed_iUnion closed
  rwa [← inter_iUnion, ← finite.closure_iUnion, covers.closure_eq, inter_univ] at combined
abbrev ClosedByTracesOnDenseLocallyFiniteFamily := @problem_10_2_114

theorem problem_10_2_113 (finite : LocallyFinite family) (covers : ⋃ i, family i = univ)
    {A : Set X} (closed : ∀ i, IsClosed (A ∩ closure (family i))) : IsClosed A :=
  problem_10_2_114 finite (covers.symm ▸ dense_univ) closed
abbrev ClosedByTracesOnCoverClosures := @problem_10_2_113

theorem problem_10_2_115 (finite : LocallyFinite family) (covers : ⋃ i, family i = univ)
    (closed : ∀ i, IsClosed (family i)) (compact : ∀ i, IsCompact (family i)) :
    CompactlyCoherentSpace X := by
  apply CompactlyCoherentSpace.of_isClosed
  intro A trace
  apply problem_10_2_113 finite covers
  intro i
  rw [(closed i).closure_eq]
  simpa [image_preimage_eq_inter_range, inter_comm] using
    (closed i).isClosedMap_subtype_val _ (trace _ (compact i))
abbrev LocallyFiniteCompactClosedCoverGivesKSpace := @problem_10_2_115

def problem_10_2_101_def (family : ι → Set X) :=
  ∀ x, ∃ N ∈ 𝓝 x, {i | (family i ∩ N).Nonempty}.Subsingleton
abbrev IndexedDiscreteFamily := @problem_10_2_101_def

theorem discreteFinite (discrete : IndexedDiscreteFamily family) : LocallyFinite family := by
  intro x
  obtain ⟨N,near,one⟩ := discrete x
  exact ⟨N,near,one.finite⟩

theorem discreteApart (discrete : IndexedDiscreteFamily family) : Pairwise (Disjoint on family) := by
  intro i j different
  apply disjoint_left.mpr
  intro x left right
  obtain ⟨N,near,one⟩ := discrete x
  exact different (one (x := i) (y := j) ⟨x,left,mem_of_mem_nhds near⟩
    ⟨x,right,mem_of_mem_nhds near⟩)

theorem problem_10_2_102 (closed : ∀ i, IsClosed (family i)) :
    IndexedDiscreteFamily family ↔ LocallyFinite family ∧ Pairwise (Disjoint on family) := by
  refine ⟨fun discrete => ⟨discreteFinite discrete, discreteApart discrete⟩, ?_⟩
  rintro ⟨finite, apart⟩ x
  obtain ⟨N,near,_,incident⟩ := p211_l30 finite closed x
  refine ⟨N,near,fun i left j right => ?_⟩
  exact Classical.byContradiction fun different =>
    disjoint_left.mp (apart different) (incident i left) (incident j right)
abbrev DiscreteClosedFamilyCriterion := @problem_10_2_102

theorem problem_10_2_101_closed [T1Space X] (S : Set X)
    (discrete : IndexedDiscreteFamily (fun x : S => ({x.val} : Set X))) : IsClosed S := by
  simpa only [example_10_2_2_union] using
    (discreteFinite discrete).isClosed_iUnion (fun _ => isClosed_singleton)
abbrev DiscreteSingletonFamilyClosedUnion := @problem_10_2_101_closed

theorem problem_10_2_101_discrete (S : Set X)
    (discrete : IndexedDiscreteFamily (fun x : S => ({x.val} : Set X))) : IsDiscrete S := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x member
  obtain ⟨N,near,one⟩ := discrete x
  have hit := mem_interior_iff_mem_nhds.mpr near
  refine ⟨interior N,isOpen_interior,Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hit,member⟩)⟩
  rintro y ⟨inside,hy⟩
  exact congrArg Subtype.val (one (x := ⟨y,hy⟩) (y := ⟨x,member⟩)
    ⟨y,rfl,interior_subset inside⟩ ⟨x,rfl,interior_subset hit⟩)
abbrev DiscreteSingletonFamilyDiscreteUnion := @problem_10_2_101_discrete

end Wilansky.TopologyForAnalysis.Chapter10
