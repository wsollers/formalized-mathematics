import Wilansky.TopologyForAnalysis.Chapter02.Bases
import Mathlib.Topology.Separation.Hausdorff

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter02
open Set Topology TopologicalSpace
variable {X : Type*}

theorem problem_2_6_1 [TopologicalSpace X] {B : Set (Set X)} (basis : IsTopologicalBasis B) :
    basisConditions B := ⟨basis.sUnion_eq,basis.exists_subset_inter⟩
abbrev NecessaryBaseConditions := @problem_2_6_1

theorem problem_2_6_2 [TopologicalSpace X] {B : Set (Set X)} (opened : ∀ U ∈ B, IsOpen U) :
    IsTopologicalBasis B ↔ ∀ U, IsOpen U → ∃ parts ⊆ B, U = ⋃₀ parts := by
  refine ⟨fun basis _ => basis.open_eq_sUnion, fun covers =>
    isTopologicalBasis_of_isOpen_of_nhds opened ?_⟩
  intro x U inside openU
  obtain ⟨parts,included,rfl⟩ := covers U openU
  obtain ⟨V,member,contains⟩ := inside
  exact ⟨V,included member,contains,subset_sUnion_of_mem member⟩
abbrev BaseByOpenUnions := @problem_2_6_2

theorem problem_2_6_3 [TopologicalSpace X] (x : X) :
    LocalBase x {U | IsOpen U ∧ x ∈ U} := by
  refine ⟨fun _ member => member.1.mem_nhds member.2,fun N near => ?_⟩
  obtain ⟨U,included,opened,inside⟩ := mem_nhds_iff.1 near
  exact ⟨U,⟨opened,inside⟩,included⟩
abbrev OpenNeighborhoodBase := @problem_2_6_3

theorem problem_2_6_4 (X : Type*) : generateFrom ({univ} : Set (Set X)) = ⊤ := by
  apply top_unique
  apply le_generateFrom
  intro U member
  exact (isOpen_top_iff U).2 (.inr (mem_singleton_iff.mp member))
abbrev WholeGeneratorIndiscrete := problem_2_6_4

theorem problem_2_6_5 (X : Type*) :
    generateFrom (range fun x : X => ({x} : Set X)) = ⊥ :=
  eq_bot_of_singletons_open fun x => isOpen_generateFrom_of_mem ⟨x,rfl⟩
abbrev SingletonGeneratorsDiscrete := problem_2_6_5

theorem problem_2_6_6 {first second : TopologicalSpace X} {B C : Set (Set X)}
    (firstBasis : IsTopologicalBasis (t := first) B)
    (secondBasis : IsTopologicalBasis (t := second) C) :
    second ≤ first ↔ ∀ x, ∀ V ∈ B, x ∈ V → ∃ W ∈ C, x ∈ W ∧ W ⊆ V := by
  constructor
  · intro finer x V member inside
    have openInFirst := IsTopologicalBasis.isOpen (t := first) firstBasis member
    exact IsTopologicalBasis.exists_subset_of_mem_open (t := second) secondBasis
      inside (finer V openInFirst)
  · intro refinement U opened
    apply (IsTopologicalBasis.isOpen_iff (t := second) secondBasis).2
    intro x inside
    obtain ⟨V, member, contains, included⟩ :=
      IsTopologicalBasis.exists_subset_of_mem_open (t := first) firstBasis inside opened
    obtain ⟨W, belongs, point, smaller⟩ := refinement x V member contains
    exact ⟨W, belongs, point, smaller.trans included⟩
abbrev BasisRefinementTest := @problem_2_6_6

theorem problem_2_6_7_a [TopologicalSpace X] {B : Set (Set X)} (basis : IsTopologicalBasis B)
    {S : Set X} (meets : ∀ U ∈ B, (U ∩ S).Nonempty) : Dense S :=
  basis.dense_iff.2 fun U member _ => meets U member
abbrev MeetingBaseImpliesDense := @problem_2_6_7_a

def strips : Set (Set (ℝ × ℝ)) := {W | ∃ U : Set ℝ, IsOpen U ∧ U.Nonempty ∧
    (W = Prod.fst ⁻¹' U ∨ W = Prod.snd ⁻¹' U)}

theorem problem_2_6_7_hint : Subbase strips := by
  have generates : (inferInstance : TopologicalSpace (ℝ × ℝ)) = generateFrom strips := by
    apply le_antisymm
    · apply le_generateFrom
      rintro _ ⟨U,opened,_,rfl | rfl⟩
      · exact opened.preimage continuous_fst
      · exact opened.preimage continuous_snd
    · intro S opened
      have rectangles := isOpen_prod_iff.1 opened
      letI := generateFrom strips
      apply isOpen_iff_mem_nhds.2
      rintro ⟨x,y⟩ inside
      obtain ⟨U,V,first,second,left,right,included⟩ := rectangles x y inside
      have horizontal : IsOpen (Prod.snd ⁻¹' V : Set (ℝ × ℝ)) :=
        isOpen_generateFrom_of_mem ⟨V,second,⟨y,right⟩,.inr rfl⟩
      have vertical : IsOpen (Prod.fst ⁻¹' U : Set (ℝ × ℝ)) :=
        isOpen_generateFrom_of_mem ⟨U,first,⟨x,left⟩,.inl rfl⟩
      exact Filter.mem_of_superset ((vertical.inter horizontal).mem_nhds ⟨left,right⟩) included
  have sameSubbase := congrArg (fun topology => @Subbase _ topology strips) generates
  exact sameSubbase.mpr (generatedSubbase strips)
abbrev CoordinateStripsGeneratePlane := problem_2_6_7_hint

theorem problem_2_6_7_b : (∀ W ∈ strips, (W ∩ diagonal ℝ).Nonempty) ∧ ¬ Dense (diagonal ℝ) := by
  constructor
  · rintro _ ⟨U,_,⟨x,member⟩,rfl | rfl⟩ <;> exact ⟨(x,x),member,rfl⟩
  · intro dense
    exact zero_ne_one (show (0:ℝ) = 1 from isClosed_diagonal.closure_subset (dense (0,1)))
abbrev DiagonalMeetsSubbaseButNotDense := problem_2_6_7_b

structure problem_2_6_101_def (V : X → Set (Set X)) : Prop where
  contains : ∀ x, ∀ U ∈ V x, x ∈ U
  whole : ∀ x, univ ∈ V x
  intersection : ∀ x, ∀ U ∈ V x, ∀ W ∈ V x, U ∩ W ∈ V x
  upwards : ∀ x, ∀ U ∈ V x, ∀ W, U ⊆ W → W ∈ V x
  localCore : ∀ x, ∀ U ∈ V x, ∃ W ∈ V x, W ⊆ U ∧ ∀ y ∈ W, W ∈ V y
abbrev Vicinities := @problem_2_6_101_def

def problem_2_6_101_hint {V : X → Set (Set X)} (law : Vicinities V) : TopologicalSpace X where
  IsOpen U := ∀ x ∈ U, U ∈ V x
  isOpen_univ x _ := law.whole x
  isOpen_inter U W first second x member := law.intersection x U (first x member.1) W (second x member.2)
  isOpen_sUnion parts opened x inside := by
    obtain ⟨U,member,contains⟩ := inside
    exact law.upwards x U (opened U member x contains) _ (subset_sUnion_of_mem member)
abbrev TopologyFromVicinities := @problem_2_6_101_hint

theorem problem_2_6_101 {V : X → Set (Set X)} (law : Vicinities V) :
    ∃! t : TopologicalSpace X, ∀ x N, N ∈ @nhds X t x ↔ N ∈ V x := by
  letI := TopologyFromVicinities law
  refine ⟨TopologyFromVicinities law,fun x N => ?_,?_⟩
  · constructor
    · intro near
      obtain ⟨U,included,opened,inside⟩ := mem_nhds_iff.1 near
      exact law.upwards x U (opened x inside) N included
    · intro member
      obtain ⟨W,belongs,included,opened⟩ := law.localCore x N member
      exact mem_nhds_iff.2 ⟨W,included,opened,law.contains _ _ belongs⟩
  · intro t agrees
    apply TopologicalSpace.ext_iff.2
    intro U
    rw [@isOpen_iff_mem_nhds X t]
    exact forall_congr' fun x => forall_congr' fun _ => agrees x U
abbrev UniqueVicinityTopology := @problem_2_6_101

def closedIntervals := {U : Set ℝ | ∃ a b, U = Icc a b}

theorem problem_2_6_102_a : ¬ IsTopologicalBasis closedIntervals := by
  intro basis
  have opened := basis.isOpen (show Icc (0:ℝ) 1 ∈ closedIntervals from ⟨0,1,rfl⟩)
  have equal := opened.interior_eq
  rw [interior_Icc] at equal
  simpa using Set.ext_iff.mp equal 0
abbrev ClosedIntervalsNotEuclideanBase := problem_2_6_102_a

theorem problem_2_6_102_b : IsTopologicalBasis (t := ⊥) closedIntervals := by
  apply isTopologicalBasis_of_isOpen_of_nhds (t := ⊥) (s := closedIntervals)
    (fun _ _ => trivial)
  intro x U inside _
  exact ⟨{x}, ⟨x, x, (Icc_self x).symm⟩, rfl, singleton_subset_iff.2 inside⟩
abbrev ClosedIntervalsDiscreteBase := problem_2_6_102_b

theorem problem_2_6_102_c : basisConditions closedIntervals :=
  @problem_2_6_1 ℝ ⊥ closedIntervals problem_2_6_102_b
abbrev ClosedIntervalBaseConditions := problem_2_6_102_c

theorem problem_2_6_103 :
    generateFrom {W : Set (ℝ × ℝ) | ∃ r, W = Prod.fst ⁻¹' {r} ∨ W = Prod.snd ⁻¹' {r}} = ⊥ := by
  apply eq_bot_of_singletons_open
  rintro ⟨x,y⟩
  have linePair : ({(x,y)} : Set (ℝ × ℝ)) = (Prod.fst ⁻¹' {x}) ∩ (Prod.snd ⁻¹' {y}) := by
    ext ⟨s,t⟩
    simp
  rw [linePair]
  apply GenerateOpen.inter
  · exact .basic _ ⟨x, .inl rfl⟩
  · exact .basic _ ⟨y, .inr rfl⟩
abbrev CoordinateLinesDiscrete := problem_2_6_103

end Wilansky.TopologyForAnalysis.Chapter02
