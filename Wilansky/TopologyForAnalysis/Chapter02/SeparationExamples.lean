import Wilansky.TopologyForAnalysis.Chapter02.ClosureProblems
import Mathlib.Topology.ExtremallyDisconnected
import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Regular

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter02
open Set Metric Topology Chapter01
variable {X : Type*}

theorem problem_2_5_102_a :
    letI := discreteSpace Bool
    closure (ball true 1) ≠ closedBall true 1 := by
  letI := discreteSpace Bool
  have cell : ball true 1 = {true} := by
    ext x
    have law (x y : Bool) : dist x y = discreteDistance x y := rfl
    cases x <;> norm_num [mem_ball,law,discreteDistance]
  rw [cell,isClosed_singleton.closure_eq,problem_2_2_5_b (X := Bool) (fun _ _ => rfl) true]
  exact fun equal => by simpa using Set.ext_iff.mp equal false
abbrev DiscExceedsCellClosure := problem_2_5_102_a

theorem problem_2_5_102_b [PseudoMetricSpace X] (x : X) (r : ℝ) :
    closure (ball x r) ⊆ closedBall x r := closure_ball_subset_closedBall
abbrev CellClosureBound := @problem_2_5_102_b

def closedPair (X : Type*) [TopologicalSpace X] :=
  ∃ A B : Set X, IsClosed A ∧ IsClosed B ∧ NonemptyProperSubset A univ ∧
    NonemptyProperSubset B univ ∧ A ∪ B = univ
def separatedOpens (X : Type*) [TopologicalSpace X] :=
  ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ NonemptyProperSubset U univ ∧
    NonemptyProperSubset V univ ∧ Disjoint U V
def thickClosedPart (X : Type*) [TopologicalSpace X] :=
  ∃ F : Set X, IsClosed F ∧ NonemptyProperSubset F univ ∧ (interior F).Nonempty
def thickNondensePart (X : Type*) [TopologicalSpace X] :=
  ∃ S : Set X, (interior S).Nonempty ∧ ¬ Dense S

private theorem complementProper {A : Set X} (proper : NonemptyProperSubset A univ) :
    NonemptyProperSubset Aᶜ univ := by
  obtain ⟨x,inside⟩ := proper.2.1
  exact ⟨subset_univ _,(ne_univ_iff_exists_notMem _).1 proper.2.2,
    fun whole => (show x ∈ Aᶜ by rw [whole]; trivial) inside⟩

section
variable [TopologicalSpace X]

theorem problem_2_5_103_a : closedPair X → separatedOpens X := by
  rintro ⟨A,B,first,second,left,right,cover⟩
  refine ⟨Aᶜ,Bᶜ,first.isOpen_compl,second.isOpen_compl,complementProper left,
    complementProper right,disjoint_left.2 fun x notA notB => ?_⟩
  exact notB ((show x ∈ A ∪ B by rw [cover]; trivial).resolve_left notA)
abbrev ClosedCoverGivesDisjointOpens := @problem_2_5_103_a

theorem problem_2_5_103_b : separatedOpens X → thickClosedPart X := by
  rintro ⟨U,V,first,second,left,right,apart⟩
  exact ⟨Uᶜ,first.isClosed_compl,complementProper left,
    right.2.1.mono (interior_maximal (fun _ member inside => disjoint_left.1 apart inside member) second)⟩
abbrev DisjointOpensGiveThickClosedPart := @problem_2_5_103_b

theorem problem_2_5_103_c : thickClosedPart X → thickNondensePart X := by
  rintro ⟨F,closed,proper,thick⟩
  exact ⟨F,thick, fun dense => proper.2.2 (closed.closure_eq.symm.trans dense.closure_eq)⟩
abbrev ProperClosedMeansNondense := @problem_2_5_103_c

theorem problem_2_5_103_d : thickNondensePart X → closedPair X := by
  rintro ⟨S,thick,missing⟩
  have proper : NonemptyProperSubset (closure S) univ :=
    ⟨subset_univ _,(thick.mono interior_subset).mono subset_closure,
      fun full => missing (dense_iff_closure_eq.2 full)⟩
  have small : NonemptyProperSubset (interior S) univ :=
    ⟨subset_univ _,thick, fun full => proper.2.2
      (eq_univ_of_subset (interior_subset.trans subset_closure) full)⟩
  refine ⟨_,_,isClosed_closure,isOpen_interior.isClosed_compl,proper,complementProper small,
    eq_univ_of_forall fun x => ?_⟩
  by_cases inside : x ∈ interior S
  · exact .inl (subset_closure (interior_subset inside))
  · exact .inr inside
abbrev ThickNondenseGivesClosedCover := @problem_2_5_103_d
end

theorem problem_2_5_104_a : closedPair ℝ := by
  refine problem_2_5_103_d ⟨Ioi 0,by rw [isOpen_Ioi.interior_eq]; exact nonempty_Ioi,?_⟩
  intro dense
  have impossible := dense (-1)
  rw [closure_Ioi] at impossible
  norm_num at impossible
abbrev RealClosedPair := problem_2_5_104_a

theorem problem_2_5_104_b [Infinite X] : ¬ @closedPair X .cofinite := by
  rintro ⟨A,B,first,second,left,right,cover⟩
  have small := ((example_2_1_9 A).1 first).resolve_left left.2.2
  have other := ((example_2_1_9 B).1 second).resolve_left right.2.2
  exact infinite_univ (α := X) (cover ▸ small.union other)
abbrev NoCofiniteClosedPair := @problem_2_5_104_b

theorem problem_2_5_105 : ∃ G D : Set ℝ, IsOpen G ∧ closure (G ∩ D) ≠ closure G ∩ closure D :=
  ⟨_,_,isOpen_Iio,problem_2_5_8_a⟩
abbrev OpenFactorNotEnough := problem_2_5_105

abbrev problem_2_5_106_def (X : Type*) [TopologicalSpace X] := ExtremallyDisconnected X
abbrev OpenClosuresOpen := problem_2_5_106_def

theorem problem_2_5_106_a [TopologicalSpace X] [DiscreteTopology X] :
    ExtremallyDisconnected X := ⟨fun _ _ => isOpen_discrete _⟩
abbrev DiscreteOpenClosures := @problem_2_5_106_a

theorem problem_2_5_106_b (X : Type*) : @ExtremallyDisconnected X .cofinite := by
  letI : TopologicalSpace X := .cofinite
  constructor
  intro U opened
  rcases U.eq_empty_or_nonempty with empty | inhabited
  · rw [empty,closure_empty]; exact isOpen_empty
  exact fun _ => (opened inhabited).subset (compl_subset_compl.mpr subset_closure)
abbrev CofiniteOpenClosures := problem_2_5_106_b

theorem problem_2_5_106_c (X : Type*) : @ExtremallyDisconnected X (CocountableTopology X) := by
  letI := CocountableTopology X
  constructor
  intro U opened
  rcases U.eq_empty_or_nonempty with empty | inhabited
  · rw [empty,closure_empty]; exact isOpen_empty
  exact fun _ => (opened inhabited).mono (compl_subset_compl.mpr subset_closure)
abbrev CocountableOpenClosures := problem_2_5_106_c

theorem problem_2_5_106_d : ¬ ExtremallyDisconnected ℝ := by
  intro extreme
  have opened := extreme.open_closure _ (isOpen_Ioi (a := (0 : ℝ)))
  rw [closure_Ioi] at opened
  have endpoint := opened.interior_eq
  rw [interior_Ici] at endpoint
  simpa using Set.ext_iff.mp endpoint 0
abbrev RealClosureNotOpen := problem_2_5_106_d

theorem problem_2_5_107_a :
    Disjoint (Ioi (0:ℝ)) (closure {0}) ∧ ¬ Disjoint ({0} : Set ℝ) (closure (Ioi 0)) := by
  rw [isClosed_singleton.closure_eq,closure_Ioi]
  simp
abbrev AsymmetricRealSeparation := problem_2_5_107_a

theorem problem_2_5_107_b :
    letI := exceptionalPoint true
    ({false} : Set Bool).Finite ∧ Disjoint ({false} : Set Bool) (closure {true}) ∧
    ¬ Disjoint ({true} : Set Bool) (closure {false}) := by
  letI := exceptionalPoint true
  have closed : IsClosed ({true} : Set Bool) := ⟨fun missing => (missing rfl).elim⟩
  rw [closed.closure_eq]
  refine ⟨finite_singleton _,by simp,fun apart => disjoint_left.1 apart (mem_singleton true) ?_⟩
  apply mem_closure_iff_nhds.2
  intro N near
  obtain ⟨U,included,opened,inside⟩ := mem_nhds_iff.1 near
  exact ⟨false,included (by rw [opened inside]; trivial),rfl⟩
abbrev FiniteAsymmetricSeparation := problem_2_5_107_b

theorem problem_2_5_107_c [PseudoMetricSpace X] {A B : Set X} (finite : A.Finite)
    (apart : Disjoint A (closure B)) : Disjoint B (closure A) := by
  refine disjoint_left.2 fun y member limit => ?_
  obtain ⟨x,inside,same⟩ := finite.isCompact.mem_closure_iff_exists_inseparable.1 limit
  exact disjoint_left.1 apart inside ((same.mem_closed_iff isClosed_closure).2 (subset_closure member))
abbrev FiniteSemimetricSeparation := @problem_2_5_107_c

open MeasureTheory in
theorem problem_2_5_108 : ∃ S ⊆ IrrationalNumbers, IsClosed S ∧ ¬ S.Countable := by
  let rationals := range ((↑) : ℚ → ℝ)
  have small : rationals.Countable := countable_range _
  have positive : 0 < volume (Icc (0 : ℝ) 1 \ rationals) := by
    rw [measure_sdiff_null (small.measure_zero volume),Real.volume_Icc]
    norm_num
  have measurable : MeasurableSet (Icc (0 : ℝ) 1 \ rationals) :=
    measurableSet_Icc.diff small.measurableSet
  obtain ⟨K, included, compact, large⟩ := measurable.exists_lt_isCompact positive
  exact ⟨K,fun _ inside => (included inside).2,compact.isClosed,
    fun countable => large.ne' (countable.measure_zero volume)⟩
abbrev ClosedUncountableIrrationals := problem_2_5_108

section
variable [TopologicalSpace X]
abbrev problem_2_5_109_def (S : Set X) := IsNowhereDense S
abbrev NowhereDense := @problem_2_5_109_def

theorem problem_2_5_110_hint {A U : Set X} (dense : Dense A) (opened : IsOpen A)
    (testOpen : IsOpen U) (inhabited : U.Nonempty) : IsOpen (U ∩ A) ∧ (U ∩ A).Nonempty :=
  ⟨testOpen.inter opened,dense_iff_inter_open.1 dense U testOpen inhabited⟩
abbrev OpenTraceOfDenseOpen := @problem_2_5_110_hint

theorem problem_2_5_110 {A B : Set X} (first : Dense A) (second : Dense B)
    (opened : IsOpen A) (_other : IsOpen B) : Dense (A ∩ B) := by
  apply dense_iff_inter_open.2
  intro U testOpen inhabited
  obtain ⟨openTrace,nonemptyTrace⟩ := problem_2_5_110_hint first opened testOpen inhabited
  rw [← inter_assoc]
  exact dense_iff_inter_open.1 second _ openTrace nonemptyTrace
abbrev DenseOpenIntersection := @problem_2_5_110

theorem problem_2_5_109 (family : Set (Set X)) (finite : family.Finite)
    (small : ∀ S ∈ family, IsNowhereDense S) : IsNowhereDense (⋃₀ family) := by
  induction family, finite using Set.Finite.induction_on with
  | empty => simpa using (isNowhereDense_empty (X := X))
  | @insert S rest _ _ induction =>
    have first := small S (mem_insert _ _)
    have second := induction fun U member => small U (.inr member)
    rw [sUnion_insert,IsNowhereDense,closure_union,interior_eq_empty_iff_dense_compl,compl_union]
    exact problem_2_5_110 (interior_eq_empty_iff_dense_compl.1 first)
      (interior_eq_empty_iff_dense_compl.1 second) isClosed_closure.isOpen_compl
      isClosed_closure.isOpen_compl
end
abbrev NowhereDenseFiniteUnion := @problem_2_5_109

end Wilansky.TopologyForAnalysis.Chapter02
