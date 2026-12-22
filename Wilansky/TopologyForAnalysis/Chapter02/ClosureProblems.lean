import Wilansky.TopologyForAnalysis.Chapter02.Neighborhoods
import Mathlib.Topology.Clopen
import Mathlib.Topology.Instances.ENNReal.Lemmas

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter02
open Set Filter Topology
variable {X : Type*}

section
variable [TopologicalSpace X] {G S : Set X}

theorem problem_2_5_1 (S N : Set X) : N ∈ 𝓝ˢ S ↔ ∀ x ∈ S, N ∈ 𝓝 x :=
  mem_nhdsSet_iff_forall
abbrev NeighborhoodPointwise := @problem_2_5_1
theorem problem_2_5_1_self (S : Set X) : IsOpen S ↔ S ∈ 𝓝ˢ S :=
  isOpen_iff_mem_nhds.trans mem_nhdsSet_iff_forall.symm
abbrev SelfNeighborhood := @problem_2_5_1_self

theorem problem_2_5_2_a (S : Set X) : IsGreatest {G | IsOpen G ∧ G ⊆ S} (interior S) :=
  ⟨⟨isOpen_interior,interior_subset⟩, fun _ member => interior_maximal member.2 member.1⟩
abbrev GreatestOpenPart := @problem_2_5_2_a
theorem problem_2_5_2_b (S : Set X) : interior S = ⋃₀ {G | IsOpen G ∧ G ⊆ S} := rfl
abbrev InteriorAsUnion := @problem_2_5_2_b
theorem problem_2_5_2_c (S : Set X) : interior (interior S) = interior S := interior_interior
abbrev InteriorIdempotent := @problem_2_5_2_c

theorem problem_2_5_3 (x : X) (S : Set X) : x ∈ closure S ↔ ∀ N ∈ 𝓝 x, (N ∩ S).Nonempty :=
  mem_closure_iff_nhds
abbrev ClosureNeighborhoodTest := @problem_2_5_3

theorem problem_2_5_4_a (S : Set X) : IsLeast {F | IsClosed F ∧ S ⊆ F} (closure S) :=
  ⟨⟨isClosed_closure,subset_closure⟩, fun _ member => closure_minimal member.2 member.1⟩
abbrev LeastClosedExtension := @problem_2_5_4_a
theorem problem_2_5_4_b (S : Set X) : IsClosed S ↔ closure S ⊆ S := closure_subset_iff_isClosed.symm
abbrev ClosedClosureTest := @problem_2_5_4_b
theorem problem_2_5_4_c (S : Set X) : closure (closure S) = closure S := closure_closure
abbrev ClosureIdempotent := @problem_2_5_4_c

theorem problem_2_5_5 (opened : IsOpen G) (apart : Disjoint G S) : Disjoint G (closure S) :=
  apart.closure_right opened
abbrev OpenDisjointFromClosure := @problem_2_5_5
theorem problem_2_5_6_a (A B : Set X) : closure (A ∪ B) = closure A ∪ closure B := closure_union
abbrev ClosureUnion := @problem_2_5_6_a
theorem problem_2_5_6_b (A B : Set X) : closure (A ∩ B) ⊆ closure A ∩ closure B := closure_inter_subset
abbrev ClosureIntersectionBound := @problem_2_5_6_b

theorem problem_2_5_7_hint {ι : Type*} (family : ι → Set X) :
    IsClosed (closure (⋃ i, family i)) ∧ ∀ i, family i ⊆ closure (⋃ i, family i) :=
  ⟨isClosed_closure,fun i => (subset_iUnion family i).trans subset_closure⟩
abbrev CommonClosedUpperBound := @problem_2_5_7_hint

theorem problem_2_5_7 {ι : Type*} (family : ι → Set X) :
    (⋃ i, closure (family i)) ⊆ closure (⋃ i, family i) :=
  iUnion_subset fun i => closure_minimal ((problem_2_5_7_hint family).2 i)
    (problem_2_5_7_hint family).1
abbrev UnionOfClosuresBound := @problem_2_5_7

theorem problem_2_5_8_a : closure (Iio (0:ℝ) ∩ Ioi 0) ≠ closure (Iio 0) ∩ closure (Ioi 0) := by
  have empty : Iio (0:ℝ) ∩ Ioi 0 = ∅ := eq_empty_of_forall_notMem fun _ member =>
    (mem_Iio.mp member.1).asymm (mem_Ioi.mp member.2)
  rw [empty,closure_empty,closure_Iio,closure_Ioi]
  exact fun same => by simpa using Set.ext_iff.mp same 0
abbrev AdjacentOpenRays := problem_2_5_8_a

theorem problem_2_5_8_b :
    let sets := fun x : Ioi (0:ℝ) => ({x.val} : Set ℝ)
    (⋃ x, closure (sets x)) ≠ closure (⋃ x, sets x) := by
  intro sets
  have union : (⋃ x, sets x) = Ioi (0:ℝ) := by
    ext y
    simp only [sets,mem_iUnion,mem_singleton_iff]
    exact ⟨fun ⟨x,equal⟩ => equal.symm ▸ x.property, fun member => ⟨⟨y,member⟩,rfl⟩⟩
  have closed (x) : closure (sets x) = sets x := isClosed_singleton.closure_eq
  simp_rw [closed,union,closure_Ioi]
  exact fun same => by simpa using Set.ext_iff.mp same 0
abbrev SingletonsMissLimit := problem_2_5_8_b

theorem problem_2_5_9_a (S : Set X) : (interior S)ᶜ = closure Sᶜ := closure_compl.symm
abbrev ExteriorClosureIdentity := @problem_2_5_9_a
theorem problem_2_5_9_b (S : Set X) : (closure S)ᶜ = interior Sᶜ := interior_compl.symm
abbrev ExteriorInteriorIdentity := @problem_2_5_9_b

theorem problem_2_5_10 (first second : TopologicalSpace X) :
    first ≤ second ↔ ∀ F, IsClosed[second] F → IsClosed[first] F := by
  refine ⟨fun finer _ closed => closed.mono finer, fun transfer U opened => ?_⟩
  have complementClosed : IsClosed[second] Uᶜ := by
    letI := second
    exact opened.isClosed_compl
  letI := first
  exact isClosed_compl_iff.1 (transfer Uᶜ complementClosed)
abbrev ClosedSetRefinement := @problem_2_5_10

theorem problem_2_5_11 (S : Set X) : Dense S ↔ ∀ U, IsOpen U → U.Nonempty → (U ∩ S).Nonempty :=
  dense_iff_inter_open
abbrev DenseOpenTest := @problem_2_5_11
theorem problem_2_5_12 (dense : Dense S) (opened : IsOpen G) : closure (G ∩ S) = closure G :=
  Subset.antisymm (closure_mono inter_subset_left)
    (closure_minimal (dense.open_subset_closure_inter opened) isClosed_closure)
abbrev DenseTraceClosure := @problem_2_5_12
theorem problem_2_5_12_inter (dense : Dense S) (opened : IsOpen G) :
    closure (G ∩ S) = closure G ∩ closure S := by
  rw [problem_2_5_12 dense opened,dense.closure_eq,inter_univ]
abbrev DenseOpenClosureIntersection := @problem_2_5_12_inter

theorem problem_2_5_13 {Y : Type*} [PseudoMetricSpace Y] (S : Set Y) :
    Metric.ediam (closure S) = Metric.ediam S := Metric.ediam_closure _
abbrev ClosurePreservesDiameter := @problem_2_5_13

theorem problem_2_5_13_hint {Y : Type*} [PseudoMetricSpace Y] {S : Set Y}
    {x y : Y} (left : x ∈ closure S) (right : y ∈ closure S) {ε D : ℝ} (positive : 0 < ε)
    (large : D - ε < dist x y) : ∃ a ∈ S, ∃ b ∈ S, D - 3*ε < dist a b := by
  obtain ⟨a,inside,first⟩ := Metric.mem_closure_iff.1 left ε positive
  obtain ⟨b,member,second⟩ := Metric.mem_closure_iff.1 right ε positive
  rw [dist_comm y b] at second
  exact ⟨a,inside,b,member,by linarith [dist_triangle x a y,dist_triangle a b y]⟩
abbrev ApproximateClosurePair := @problem_2_5_13_hint

theorem problem_2_5_14 (S : Set X) : Dense S ↔ interior Sᶜ = ∅ := by
  rw [interior_eq_empty_iff_dense_compl,compl_compl]
abbrev DenseComplementEmptyInterior := @problem_2_5_14

theorem problem_2_5_15_def (S : Set X) : frontier S = closure S ∩ closure Sᶜ :=
  frontier_eq_closure_inter_closure
abbrev BoundaryByClosures := @problem_2_5_15_def
theorem problem_2_5_15_a (S : Set X) : frontier S = closure S \ interior S := rfl
abbrev BoundaryDifference := @problem_2_5_15_a
theorem problem_2_5_15_b (S : Set X) : IsClosed (frontier S) := isClosed_frontier
abbrev BoundaryClosed := @problem_2_5_15_b
theorem problem_2_5_15_c (S : Set X) : frontier S = ∅ ↔ IsClopen S :=
  isClopen_iff_frontier_eq_empty.symm
abbrev EmptyBoundaryTest := @problem_2_5_15_c
theorem problem_2_5_15_d (opened : IsOpen G) : interior (frontier G) = ∅ := by
  rw [← frontier_compl G]
  exact interior_frontier opened.isClosed_compl
abbrev OpenBoundaryThin := @problem_2_5_15_d

theorem problem_2_5_17 : IndiscreteTopology X ↔ ∀ x : X, Dense ({x} : Set X) := by
  constructor
  · intro indiscrete x
    exact dense_indiscrete (singleton_nonempty _)
  intro dense
  refine ⟨top_unique fun U opened => (TopologicalSpace.isOpen_top_iff U).2 ?_⟩
  rcases U.eq_empty_or_nonempty with empty | inhabited
  · exact .inl empty
  right
  apply eq_univ_of_forall
  intro x
  obtain ⟨y,inside,equal⟩ := dense_iff_inter_open.1 (dense x) U opened inhabited
  exact (mem_singleton_iff.1 equal) ▸ inside
abbrev AllSingletonsDense := @problem_2_5_17

abbrev problem_2_5_101_def (S : Set X) := derivedSet S
abbrev AccumulationSet := @problem_2_5_101_def
theorem problem_2_5_101 (S : Set X) : closure S = S ∪ derivedSet S := closure_eq_self_union_derivedSet S
abbrev ClosureByAccumulation := @problem_2_5_101

end

def exceptionalPoint (point : X) : TopologicalSpace X where
  IsOpen U := point ∈ U → U = univ
  isOpen_univ _ := rfl
  isOpen_inter U V first second inside := by rw [first inside.1,second inside.2,inter_univ]
  isOpen_sUnion parts members inside := by
    obtain ⟨U,member,contains⟩ := inside
    exact eq_univ_of_univ_subset ((members U member contains) ▸ subset_sUnion_of_mem member)

theorem problem_2_5_16_a :
    letI := exceptionalPoint (2 : Fin 3)
    interior ({1} : Set (Fin 3)) = {1} := by
  letI := exceptionalPoint (2 : Fin 3)
  have opened : IsOpen ({1} : Set (Fin 3)) :=
    fun member => ((show (2 : Fin 3) ≠ 1 by decide) member).elim
  exact opened.interior_eq
abbrev ThreePointSingletonInterior := problem_2_5_16_a

theorem problem_2_5_16_b :
    letI := exceptionalPoint (2 : Fin 3)
    derivedSet ({1} : Set (Fin 3)) = {2} ∧ closure ({1} : Set (Fin 3)) = {1,2} := by
  letI := exceptionalPoint (2 : Fin 3)
  have isolated (x : Fin 3) (other : x ≠ 2) : IsOpen ({x} : Set (Fin 3)) :=
    fun member => (other (Eq.symm member)).elim
  have limit : derivedSet ({1} : Set (Fin 3)) = {2} := by
    ext x
    rw [mem_derivedSet,accPt_iff_nhds,mem_singleton_iff]
    constructor
    · intro accumulates
      by_contra other
      obtain ⟨y,member,different⟩ := accumulates _ ((isolated x other).mem_nhds rfl)
      exact different member.1
    · rintro rfl U near
      obtain ⟨V,included,opened,inside⟩ := mem_nhds_iff.1 near
      exact ⟨1,⟨included (by rw [opened inside]; trivial),rfl⟩,by decide⟩
  refine ⟨limit, ?_⟩
  rw [closure_eq_self_union_derivedSet, limit]
  ext x
  simp [or_comm]
abbrev ThreePointClusterCalculation := problem_2_5_16_b

end Wilansky.TopologyForAnalysis.Chapter02
