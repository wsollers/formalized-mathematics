import Copson.MetricSpaces.Chapter03.Adherence
import Mathlib.Topology.Instances.Irrational

noncomputable section
open Set
namespace Copson.MetricSpaces.Chapter03

variable {X ι : Type*} [MetricSpace X] {A B : Set X}

abbrev p039_l03 (A : Set X) := closure A
abbrev AdherentPoints := @p039_l03

theorem p039_l06 (A : Set X) : A ⊆ closure A := subset_closure
abbrev IncludedInClosure := @p039_l06

theorem p039_l06_b (A : Set X) : IsClosed A ↔ A = closure A :=
  closure_eq_iff_isClosed.symm.trans eq_comm
abbrev ClosedByClosure := @p039_l06_b

theorem p039_l06_c (a b : ℝ) : IsClosed (Icc a b) := isClosed_Icc
abbrev ClosedRealSegment := p039_l06_c

theorem p039_l09 (A : Set X) : IsClosed (closure A) ∧ closure (closure A) = closure A :=
  ⟨isClosed_closure, closure_closure⟩
abbrev ClosedIdempotentClosure := @p039_l09

theorem p039_l21 (inside : A ⊆ B) : closure A ⊆ closure B := closure_mono inside
abbrev ClosureMonotonicity := @p039_l21

theorem p039_l25 (A B : Set X) : closure (A ∪ B) = closure A ∪ closure B := closure_union
abbrev ClosureOfUnion := @p039_l25

theorem p039_l25_b (A B : Set X) : closure (A ∩ B) ⊆ closure A ∩ closure B :=
  closure_inter_subset
abbrev ClosureOfIntersectionBound := @p039_l25_b

-- Shows that the bar lost from the last B in our scan is needed.
theorem p042_l03_counterexample :
    ¬ closure (Ici (1 : ℝ) ∪ Ioi 0) ⊆ closure (Ici 1) ∪ Ioi 0 := by
  intro contains
  have limit : (0 : ℝ) ∈ closure (Ioi 0) := by
    rw [closure_Ioi]
    exact self_mem_Ici
  have impossible := contains (closure_mono subset_union_right limit)
  rw [isClosed_Ici.closure_eq] at impossible
  rcases impossible with large | positive
  · exact zero_lt_one.not_ge (mem_Ici.mp large)
  · exact lt_irrefl _ (mem_Ioi.mp positive)
abbrev MissingSecondClosureLosesEndpoint := p042_l03_counterexample

theorem p042_l03 (A B : Set X) : closure (A ∪ B) ⊆ closure A ∪ closure B :=
  (p039_l25 A B).subset
abbrev BothClosuresCoverUnionClosure := @p042_l03

theorem p042_l04 [Finite ι] (family : ι → Set X) :
    closure (⋃ i, family i) = ⋃ i, closure (family i) :=
  closure_iUnion_of_finite family
abbrev ClosureOfFiniteUnion := @p042_l04

theorem p042_l07 (family : ι → Set X) :
    (⋃ i, closure (family i)) ⊆ closure (⋃ i, family i) :=
  iUnion_subset fun i => closure_mono (subset_iUnion family i)
abbrev ClosureOfArbitraryUnionBound := @p042_l07

theorem p042_l05 :
    ∃ family : Ioi (0 : ℝ) → Set ℝ,
      (⋃ i, closure (family i)) ⊂ closure (⋃ i, family i) := by
  let family : Ioi (0 : ℝ) → Set ℝ := fun i => {i.val}
  have covered : (⋃ i, family i) = Ioi (0 : ℝ) := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨i, member⟩
      exact (mem_singleton_iff.mp member).symm ▸ i.property
    · exact fun positive => ⟨⟨x, positive⟩, rfl⟩
  refine ⟨family, p042_l07 family, fun reverse => ?_⟩
  have endpoint : (0 : ℝ) ∈ closure (⋃ i, family i) := by
    rw [covered, closure_Ioi]
    exact self_mem_Ici
  obtain ⟨i, inside⟩ := mem_iUnion.mp (reverse endpoint)
  rw [show closure (family i) = {i.val} from isClosed_singleton.closure_eq] at inside
  exact (ne_of_lt (mem_Ioi.mp i.property)) (mem_singleton_iff.mp inside)
abbrev InfiniteSingletonUnionFailure := p042_l05

theorem p042_l14 (family : ι → Set X) :
    closure (⋂ i, family i) ⊆ ⋂ i, closure (family i) :=
  subset_iInter fun i => closure_mono (iInter_subset family i)
abbrev ClosureOfArbitraryIntersectionBound := @p042_l14

abbrev realRationals := range ((↑) : ℚ → ℝ)

theorem p042_l18 :
    realRationals ∩ {x | Irrational x} = ∅ ∧
    closure realRationals = univ ∧ closure {x : ℝ | Irrational x} = univ :=
  ⟨inter_compl_self realRationals, (show Dense realRationals from Rat.denseRange_cast).closure_eq,
    dense_irrational.closure_eq⟩
abbrev DisjointDenseArithmeticSets := p042_l18

theorem p042_l16 :
    closure (realRationals ∩ {x | Irrational x}) ⊂
      closure realRationals ∩ closure {x : ℝ | Irrational x} := by
  rw [p042_l18.1, closure_empty, p042_l18.2.1, p042_l18.2.2, inter_self]
  exact ⟨empty_subset _, fun reverse => reverse (mem_univ (0 : ℝ))⟩
abbrev StrictIntersectionClosureBound := p042_l16

end Copson.MetricSpaces.Chapter03
