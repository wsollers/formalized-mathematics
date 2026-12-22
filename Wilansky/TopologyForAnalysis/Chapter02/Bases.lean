import Wilansky.TopologyForAnalysis.Chapter02.Neighborhoods
import Mathlib.Topology.Bases

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter02
open Set Topology TopologicalSpace
variable {X : Type*}

theorem p041_l61 [TopologicalSpace X] {U V : Set X} (first : IsOpen U) (second : IsOpen V) :
    IsOpen (U ∪ V) := first.union second
abbrev TwoOpensForceUnion := @p041_l61

theorem p042_l04 : ∃ topology : TopologicalSpace ℝ, IsOpen[topology] (Ioo 0 1) ∧
    topology ≠ NaturalRealTopology ∧
    ∀ U, IsOpen[topology] U ↔ U = ∅ ∨ U = Ioo 0 1 ∨ U = univ := by
  have rayOpen : IsOpen[NaturalRealTopology] (Ioi 0) := isOpen_Ioi
  obtain ⟨topology, opens⟩ := (p029_l20 _).1 (problem_2_1_2 (Ioo (0:ℝ) 1))
  refine ⟨topology, (opens _).1 (.inr (.inl rfl)), ?_, fun U => (opens U).symm⟩
  intro sameTopology
  rw [sameTopology] at opens
  rcases (opens (Ioi 0)).2 rayOpen with empty | interval | full
  · simpa using Set.ext_iff.mp empty 1
  · simpa using Set.ext_iff.mp interval 1
  · simpa using Set.ext_iff.mp full 0
abbrev OneIntervalUnderdeterminesTopology := p042_l04

theorem p042_l08 : IsTopologicalBasis {U : Set ℝ | ∃ a b, U = Ioo a b} := by
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨a,b,rfl⟩; exact isOpen_Ioo
  · intro x U inside opened
    obtain ⟨r,positive,included⟩ := (example_2_1_7 _).1 opened x inside
    exact ⟨_,⟨_,_,rfl⟩,⟨by linarith,by linarith⟩,included⟩
abbrev AllIntervalsGenerateEuclidean := p042_l08

def definition_2_6_1 [TopologicalSpace X] (x : X) (B : Set (Set X)) :=
  (∀ U ∈ B, U ∈ 𝓝 x) ∧ ∀ N ∈ 𝓝 x, ∃ U ∈ B, U ⊆ N
abbrev LocalBase := @definition_2_6_1

section
variable [PseudoMetricSpace X] (x : X)

theorem example_2_6_1_a : LocalBase x (range fun n => Metric.ball x (reciprocal n)) := by
  constructor
  · rintro _ ⟨n,rfl⟩; exact Metric.ball_mem_nhds _ (reciprocalPositive n)
  · intro N near
    obtain ⟨r,positive,included⟩ := Metric.mem_nhds_iff.1 near
    obtain ⟨n,small⟩ := smallReciprocal positive
    exact ⟨_,⟨n,rfl⟩,(Metric.ball_subset_ball small.le).trans included⟩
abbrev ReciprocalCellBase := @example_2_6_1_a

theorem example_2_6_1_b : LocalBase x (range fun n => Metric.closedBall x (reciprocal n)) := by
  constructor
  · rintro _ ⟨n,rfl⟩; exact Metric.closedBall_mem_nhds _ (reciprocalPositive n)
  · intro N near
    obtain ⟨r,positive,included⟩ := Metric.mem_nhds_iff.1 near
    obtain ⟨n,small⟩ := smallReciprocal positive
    exact ⟨_,⟨n,rfl⟩,(Metric.closedBall_subset_ball small).trans included⟩
abbrev ReciprocalDiscBase := @example_2_6_1_b

theorem example_2_6_1_c : LocalBase x ((range fun n => Metric.ball x (reciprocal n)) ∪
    (range fun n => Metric.closedBall x (reciprocal n))) := by
  refine ⟨fun U member => member.elim ((example_2_6_1_a x).1 U) ((example_2_6_1_b x).1 U),?_⟩
  intro N near
  obtain ⟨U,member,included⟩ := (example_2_6_1_a x).2 N near
  exact ⟨U,.inl member,included⟩
abbrev CombinedReciprocalBase := @example_2_6_1_c
end

theorem definition_2_6_2 [TopologicalSpace X] (B : Set (Set X)) :
    IsTopologicalBasis B ↔ (∀ U ∈ B, IsOpen U) ∧ ∀ x : X, ∃ localFamily ⊆ B, LocalBase x localFamily := by
  constructor
  · intro basis
    refine ⟨fun _ member => basis.isOpen member,fun x => ⟨{U ∈ B | x ∈ U},sep_subset _ _,
      fun _ member => basis.mem_nhds member.1 member.2,?_⟩⟩
    intro N near
    obtain ⟨U,member,inside,included⟩ := basis.mem_nhds_iff.1 near
    exact ⟨U,⟨member,inside⟩,included⟩
  · rintro ⟨opened,locals⟩
    apply isTopologicalBasis_of_isOpen_of_nhds opened
    intro x U inside openU
    obtain ⟨family,included,localBasis⟩ := locals x
    obtain ⟨V,member,smaller⟩ := localBasis.2 _ (openU.mem_nhds inside)
    exact ⟨V,included member,mem_of_mem_nhds (localBasis.1 _ member),smaller⟩
abbrev BaseByLocalFamilies := @definition_2_6_2

def p042_l28 [TopologicalSpace X] (B : Set (Set X)) := B.Countable ∧ IsTopologicalBasis B
abbrev BasicSequence := @p042_l28

theorem example_2_6_2 [PseudoMetricSpace X] :
    IsTopologicalBasis {U : Set X | ∃ x n, U = Metric.ball x (reciprocal n)} := by
  apply (definition_2_6_2 _).2
  constructor
  · rintro _ ⟨_,_,rfl⟩; exact Metric.isOpen_ball
  · intro x
    refine ⟨_,?_,example_2_6_1_a x⟩
    rintro _ ⟨n,rfl⟩
    exact ⟨x,n,rfl⟩
abbrev GlobalReciprocalCellBase := @example_2_6_2

theorem theorem_2_6_1 {first second : TopologicalSpace X} {B : Set (Set X)}
    (firstBasis : IsTopologicalBasis (t := first) B)
    (secondBasis : IsTopologicalBasis (t := second) B) : first = second := by
  have firstGenerated : first = generateFrom B := by
    letI := first
    exact firstBasis.eq_generateFrom
  letI := second
  exact firstGenerated.trans secondBasis.eq_generateFrom.symm
abbrev CommonBaseDeterminesTopology := @theorem_2_6_1

def basisConditions (B : Set (Set X)) := ⋃₀ B = univ ∧
  ∀ U ∈ B, ∀ V ∈ B, ∀ x ∈ U ∩ V, ∃ W ∈ B, x ∈ W ∧ W ⊆ U ∩ V

private theorem generatedBasis {B : Set (Set X)} (valid : basisConditions B) :
    IsTopologicalBasis (t := generateFrom B) B := by
  letI := generateFrom B
  exact ⟨valid.2, valid.1, rfl⟩

theorem theorem_2_6_2 {B : Set (Set X)} (valid : basisConditions B) :
    ∃! t : TopologicalSpace X, IsTopologicalBasis (t := t) B :=
  ⟨generateFrom B, generatedBasis valid, fun _ basis => theorem_2_6_1 basis (generatedBasis valid)⟩
abbrev UniqueBaseTopology := @theorem_2_6_2

theorem p043_l06 {B : Set (Set X)} (valid : basisConditions B) (U : Set X) :
    IsOpen[generateFrom B] U ↔ ∃ parts ⊆ B, U = ⋃₀ parts := by
  letI := generateFrom B
  exact (generatedBasis valid).open_iff_eq_sUnion
abbrev OpenUnionsConstruction := @p043_l06

def finiteIntersections (B : Set (Set X)) :=
  (fun family => ⋂₀ family) '' {family : Set (Set X) | family.Finite ∧ family ⊆ B}
def definition_2_6_3 [TopologicalSpace X] (B : Set (Set X)) :=
  (∀ U ∈ B, IsOpen U) ∧ IsTopologicalBasis (finiteIntersections B)
abbrev Subbase := @definition_2_6_3

theorem theorem_2_6_3 [TopologicalSpace X] (B : Set (Set X)) :
    Subbase B ↔ (∀ U ∈ B, IsOpen U) ∧
    ∀ x : X, ∀ N ∈ 𝓝 x, ∃ family : Set (Set X), family.Finite ∧ family ⊆ B ∧
      x ∈ ⋂₀ family ∧ ⋂₀ family ⊆ N := by
  constructor
  · rintro ⟨opened,basis⟩
    refine ⟨opened,fun x N near => ?_⟩
    obtain ⟨_,⟨family,⟨finite,included⟩,rfl⟩,inside,smaller⟩ := basis.mem_nhds_iff.1 near
    exact ⟨family,finite,included,inside,smaller⟩
  · rintro ⟨opened,localTest⟩
    refine ⟨opened,isTopologicalBasis_of_isOpen_of_nhds ?_ ?_⟩
    · rintro _ ⟨family,⟨finite,included⟩,rfl⟩
      exact finite.isOpen_sInter fun U member => opened _ (included member)
    · intro x U inside openU
      obtain ⟨family,finite,included,contains,smaller⟩ := localTest x U (openU.mem_nhds inside)
      exact ⟨_,⟨family,⟨finite,included⟩,rfl⟩,contains,smaller⟩
abbrev SubbaseNeighborhoodTest := @theorem_2_6_3

theorem generatedSubbase (B : Set (Set X)) : @Subbase _ (generateFrom B) B := by
  letI := generateFrom B
  exact ⟨fun _ member => isOpen_generateFrom_of_mem member, isTopologicalBasis_of_subbasis (s := B) rfl⟩

theorem theorem_2_6_4 {B : Set (Set X)} (_cover : ⋃₀ B = univ) :
    ∃! t : TopologicalSpace X, @Subbase _ t B :=
  ⟨generateFrom B,generatedSubbase B,fun _ basis => theorem_2_6_1 basis.2 (generatedSubbase B).2⟩
abbrev UniqueSubbaseTopology := @theorem_2_6_4

theorem p043_l51 (B : Set (Set X)) : basisConditions (finiteIntersections B) := by
  letI := generateFrom B
  have basis := (generatedSubbase B).2
  exact ⟨basis.sUnion_eq, basis.exists_subset_inter⟩
abbrev FiniteMeetsSatisfyBaseConditions := @p043_l51

theorem p043_l57 (B : Set (Set X)) :
    ⋃₀ insert univ B = univ ∧ generateFrom (insert univ B) = generateFrom B :=
  ⟨by simp,generateFrom_insert_univ⟩
abbrev AdjoinWholeSpace := @p043_l57

theorem p043_l59 (B : Set (Set X)) (x : X) (outside : x ∉ ⋃₀ B) (N : Set X) :
    N ∈ @nhds X (generateFrom B) x ↔ N = univ := by
  letI := generateFrom B
  refine ⟨fun near => ?_, by rintro rfl; exact Filter.univ_mem⟩
  obtain ⟨family,_,included,inside,smaller⟩ :=
    ((theorem_2_6_3 _).1 (generatedSubbase B)).2 x N near
  have empty : family = ∅ := eq_empty_of_forall_notMem fun U member =>
    outside ⟨U,included member,mem_sInter.1 inside U member⟩
  exact eq_univ_of_subset smaller (by rw [empty,sInter_empty])
abbrev OutsideGeneratorsOnlyWholeNeighborhood := @p043_l59

end Wilansky.TopologyForAnalysis.Chapter02
