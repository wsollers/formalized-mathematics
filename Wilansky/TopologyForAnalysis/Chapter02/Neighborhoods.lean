import Wilansky.TopologyForAnalysis.Chapter02.NaturalSpaces
import Mathlib.Topology.DerivedSet
import Mathlib.Topology.NhdsSet
import Mathlib.Topology.NhdsWithin
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.Algebra.Order.Archimedean

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter02
open Set Filter Topology Chapter01
variable {X : Type*}

section
variable [TopologicalSpace X]

theorem p038_l22 (x : X) (N : Set X) : N ∈ 𝓝 x ↔ ∃ U ⊆ N, IsOpen U ∧ x ∈ U := mem_nhds_iff
abbrev NeighborhoodTest := @p038_l22

def p038_l25 (x : X) (N : Set X) := x ∉ N ∧ insert x N ∈ 𝓝 x
abbrev DeletedNeighborhood := @p038_l25

theorem p038_l26 : Ico (0 : ℝ) 1 ∈ 𝓝 (1/2) ∧ ¬ IsOpen (Ico (0 : ℝ) 1) :=
  ⟨mem_of_superset (isOpen_Ioo.mem_nhds (show (1/2 : ℝ) ∈ Ioo 0 1 by norm_num))
    Ioo_subset_Ico_self,problem_2_1_1_a⟩
abbrev NonopenNeighborhood := p038_l26

theorem theorem_2_5_1 (U : Set X) : IsOpen U ↔ ∀ x ∈ U, U ∈ 𝓝 x := isOpen_iff_mem_nhds
abbrev PointwiseOpenness := @theorem_2_5_1

theorem p038_l39 (S N : Set X) : N ∈ 𝓝ˢ S ↔ ∃ U, IsOpen U ∧ S ⊆ U ∧ U ⊆ N :=
  mem_nhdsSet_iff_exists
abbrev SetNeighborhoodTest := @p038_l39

theorem p038_l42 (x : X) (N : Set X) : N ∈ 𝓝ˢ ({x} : Set X) ↔ N ∈ 𝓝 x := by
  simp [mem_nhdsSet_iff_forall]
abbrev SingletonNeighborhood := @p038_l42

theorem p038_l44 (x : X) (S : Set X) :
    AccPt x (𝓟 S) ↔ ∀ N, DeletedNeighborhood x N → (N ∩ S).Nonempty := by
  rw [accPt_iff_nhds]
  constructor
  · rintro accumulates N ⟨_,near⟩
    obtain ⟨y,⟨inside,member⟩,different⟩ := accumulates _ near
    exact ⟨y, (mem_insert_iff.1 inside).resolve_left different, member⟩
  · intro meets N near
    have deleted : DeletedNeighborhood x (N \ {x}) :=
      ⟨fun inside => inside.2 rfl,mem_of_superset near fun y inside => by
        by_cases equal : y = x
        · exact .inl equal
        · exact .inr ⟨inside,equal⟩⟩
    obtain ⟨y,⟨inside,different⟩,member⟩ := meets _ deleted
    exact ⟨y,⟨inside,member⟩,different⟩
abbrev DeletedNeighborhoodAccumulation := @p038_l44

theorem p038_l45 (x : X) (S : Set X) :
    AccPt x (𝓟 S) ↔ ∀ N ∈ 𝓝 x, ∃ y ∈ N ∩ S, y ≠ x := accPt_iff_nhds
abbrev DistinctNeighborCriterion := @p038_l45

theorem theorem_2_5_2 (F : Set X) : IsClosed F ↔ ∀ x, AccPt x (𝓟 F) → x ∈ F :=
  isClosed_iff_accPt
abbrev ClosedUnderAccumulation := @theorem_2_5_2

theorem p038_l51 (F : Set X) (none : ∀ x, ¬ AccPt x (𝓟 F)) : IsClosed F :=
  (theorem_2_5_2 F).2 fun x accumulates => (none x accumulates).elim
abbrev NoAccumulationClosed := @p038_l51

theorem p039_l06 (x : X) (S : Set X) : x ∈ interior S ↔ S ∈ 𝓝 x := mem_interior_iff_mem_nhds
abbrev InteriorMembership := @p039_l06
theorem p039_l08 (S : Set X) : IsOpen (interior S) := isOpen_interior
abbrev InteriorOpen := @p039_l08
abbrev p039_l09 (S : Set X) := (interior S).Nonempty
abbrev HasInterior := @p039_l09

theorem p039_l10 (S : Set X) : closure S = ⋂₀ {F | IsClosed F ∧ S ⊆ F} := rfl
abbrev ClosureIntersection := @p039_l10
theorem p039_l11 (S : Set X) : S ⊆ closure S ∧ IsClosed (closure S) :=
  ⟨subset_closure,isClosed_closure⟩
abbrev ClosedExtension := @p039_l11

end

theorem example_2_5_1_extended [PseudoMetricSpace X] (x : X) (S : Set X) :
    x ∈ closure S ↔ Metric.infEDist x S = 0 := Metric.mem_closure_iff_infEDist_zero
abbrev ExtendedZeroDistanceCriterion := @example_2_5_1_extended

theorem example_2_5_1_counterexample :
    Metric.infDist (0 : ℝ) ∅ = 0 ∧ (0 : ℝ) ∉ closure (∅ : Set ℝ) := by simp
abbrev EmptyDistanceException := example_2_5_1_counterexample

-- `S.Nonempty` added because of Errata Wilansky-006.
theorem example_2_5_1_corrected [PseudoMetricSpace X] (x : X) {S : Set X} (inhabited : S.Nonempty) :
    x ∈ closure S ↔ Metric.infDist x S = 0 := Metric.mem_closure_iff_infDist_zero inhabited
abbrev ZeroDistanceToNonemptySet := @example_2_5_1_corrected

theorem lemma_2_5_1 (first second : TopologicalSpace X) :
    first ≤ second ↔ ∀ S, closure[first] S ⊆ closure[second] S := by
  refine ⟨fun finer _ => closure.mono finer, fun smaller U opened => ?_⟩
  have complementBound : closure[second] Uᶜ ⊆ Uᶜ := by
    letI := second
    exact opened.isClosed_compl.closure_subset
  letI := first
  exact isClosed_compl_iff.1 (isClosed_of_closure_subset ((smaller Uᶜ).trans complementBound))
abbrev RefinementByClosures := @lemma_2_5_1

theorem theorem_2_5_3 (first second : TopologicalSpace X) :
    first = second ↔ ∀ S, closure[first] S = closure[second] S := by
  constructor
  · rintro rfl _; rfl
  · exact fun same => le_antisymm ((lemma_2_5_1 _ _).2 fun S => (same S).le)
      ((lemma_2_5_1 _ _).2 fun S => (same S).ge)
abbrev TopologyDeterminedByClosure := @theorem_2_5_3

theorem p039_l47 [TopologicalSpace X] (S : Set X) : Dense S ↔ closure S = univ :=
  dense_iff_closure_eq
abbrev DenseClosureTest := @p039_l47

theorem p039_l48 :
    Dense (range ((↑) : ℚ → ℝ)) ∧ Dense IrrationalNumbers ∧ ¬ Dense (range ((↑) : ℤ → ℝ)) := by
  refine ⟨Rat.denseRange_cast,dense_irrational,fun dense => ?_⟩
  obtain ⟨z,equal⟩ := Real.isClosed_range_intCast.closure_subset (dense (1/2))
  have between : (0 : ℝ) < z ∧ (z : ℝ) < 1 := by rw [equal]; norm_num
  have integer : (0 : ℤ) < z ∧ z < 1 := by exact_mod_cast between
  omega
abbrev DenseRealsExamples := p039_l48

theorem p039_l49_discrete [TopologicalSpace X] [DiscreteTopology X] (S : Set X) :
    Dense S ↔ S = univ := dense_discrete
abbrev DiscreteDenseOnlyWhole := @p039_l49_discrete
theorem p039_l49_indiscrete [TopologicalSpace X] [IndiscreteTopology X] {S : Set X}
    (inhabited : S.Nonempty) : Dense S := dense_indiscrete inhabited
abbrev IndiscreteNonemptyDense := @p039_l49_indiscrete

def p039_l50 (S : Set X) (family : Set (Set X)) := S ⊆ ⋃₀ family
abbrev Covers := @p039_l50
def p039_l52 [TopologicalSpace X] (S : Set X) (family : Set (Set X)) :=
  Covers S family ∧ ∀ U ∈ family, IsOpen U
abbrev OpenCover := @p039_l52
def p039_l53 (S : Set X) (family smaller : Set (Set X)) := smaller ⊆ family ∧ Covers S smaller
abbrev Subcover := @p039_l53

theorem example_2_5_2 :
    let family := Ioo (-1 : ℝ) '' Ioo 0 2
    let rational := Ioo (-1 : ℝ) '' (Ioo 0 2 ∩ range ((↑) : ℚ → ℝ))
    OpenCover (Ioo 0 2) family ∧ ¬ Covers (Icc 0 2) family ∧ Subcover (Ioo 0 2) family rational := by
  intro family rational
  have included : rational ⊆ family := image_mono inter_subset_left
  have covers : Covers (Ioo 0 2) rational := by
    rintro x ⟨positive,below⟩
    obtain ⟨q,above,upper⟩ := exists_rat_btwn below
    exact ⟨_,⟨q,⟨⟨positive.trans above,upper⟩,⟨q,rfl⟩⟩,rfl⟩,by exact ⟨by linarith,above⟩⟩
  refine ⟨⟨Subset.trans covers (sUnion_mono included),?_⟩,?_,included,covers⟩
  · rintro _ ⟨_,_,rfl⟩; exact isOpen_Ioo
  · intro full
    obtain ⟨_,⟨x,member,rfl⟩,inside⟩ := full (right_mem_Icc.2 (by norm_num))
    exact (not_lt.mpr member.2.le) inside.2
abbrev RationalEndpointSubcover := example_2_5_2

end Wilansky.TopologyForAnalysis.Chapter02
