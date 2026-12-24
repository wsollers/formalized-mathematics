import Wilansky.TopologyForAnalysis.Chapter05.LocalCompactness
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.Homeomorph.Lemmas

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter05
open Set Topology TopologicalSpace Filter OnePoint

theorem p097_l07 (X : Type*) [TopologicalSpace X] [Uncountable X] [DiscreteTopology X] :
    LindelofSpace (OnePoint X) ∧ ¬ IsLindelof (range ((↑) : X → OnePoint X)) := by
  refine ⟨inferInstance,fun small => problem_5_3_5 (X := X) ?_⟩
  apply isLindelof_univ_iff.mp
  apply OnePoint.isOpenEmbedding_coe.isEmbedding.isLindelof_iff.mpr
  rwa [image_univ]
abbrev LindelofSpaceWithNonLindelofSubspace := p097_l07

theorem p100_l20 : ∃ G : Set ℝ, IsLindelof G ∧ ¬ IsGδ Gᶜ := by
  let Q := range ((↑) : ℚ → ℝ)
  refine ⟨Qᶜ,HereditarilyLindelofSpace.isLindelof _,?_⟩
  rw [compl_compl]
  intro rationalGDelta
  let pieces (flag : Bool) := if flag then Q else Qᶜ
  have nice : ∀ flag, IsGδ (pieces flag)
    | false => (countable_range _).isGδ_compl
    | true => rationalGDelta
  have dense : ∀ flag, Dense (pieces flag)
    | false => dense_irrational
    | true => Rat.denseRange_cast
  obtain ⟨x,member⟩ := (dense_iInter_of_Gδ nice dense).nonempty
  exact (show x ∉ Q from mem_iInter.mp member false) (mem_iInter.mp member true)
abbrev LindelofIrrationalsWithNonGDeltaComplement := p100_l20

abbrev CountableParts := {A : Set ℝ // A.Countable}

-- In the lower-set topology each countable family of points has an
-- upper bound, but there is no point above every singleton.
def lowerTopology : TopologicalSpace CountableParts where
  IsOpen U := ∀ A ∈ U, ∀ B : CountableParts, B.val ⊆ A.val → B ∈ U
  isOpen_univ := fun _ _ _ _ => trivial
  isOpen_inter _ _ first second := fun _ member _ smaller =>
    ⟨first _ member.1 _ smaller,second _ member.2 _ smaller⟩
  isOpen_sUnion family opened := by
    rintro A ⟨U,member,hit⟩ B smaller
    exact ⟨U,member,opened U member A hit B smaller⟩

theorem p100_l54 : @CountablyCompactSpace CountableParts lowerTopology ∧
    ¬ @CompactSpace CountableParts lowerTopology := by
  letI := lowerTopology
  constructor
  · apply p100_l52.mpr
    intro U opened cover
    by_contra noFinite
    have misses (n : ℕ) : ∃ A, A ∉ U n := by
      by_contra! full
      exact noFinite ⟨{n},fun A _ => mem_iUnion₂.mpr ⟨n,by simp,full A⟩⟩
    choose A outside using misses
    let upper : CountableParts :=
      ⟨⋃ n, (A n).val,countable_iUnion fun n => (A n).property⟩
    obtain ⟨n,hit⟩ := mem_iUnion.mp (cover (mem_univ upper))
    have belowUpper : (A n).val ⊆ upper.val := subset_iUnion (fun k => (A k).val) n
    exact outside n (opened n upper hit (A n) belowUpper)
  · intro compact
    let avoids (x : ℝ) := {A : CountableParts | x ∉ A.val}
    have opened (x : ℝ) : IsOpen (avoids x) :=
      fun _ misses _ smaller hit => misses (smaller hit)
    have cover : univ ⊆ ⋃ x, avoids x := by
      intro A _
      have proper : A.val ≠ univ := fun full =>
        not_countable_univ (α := ℝ) (full ▸ A.property)
      obtain ⟨x,absent⟩ := (Set.ne_univ_iff_exists_notMem A.val).mp proper
      exact mem_iUnion.mpr ⟨x,absent⟩
    obtain ⟨J,finite⟩ := p100_l50.mp compact avoids opened cover
    let point : CountableParts := ⟨J,J.finite_toSet.countable⟩
    obtain ⟨x,selected,misses⟩ := mem_iUnion₂.mp (finite (mem_univ point))
    exact misses selected
abbrev CountablyCompactWithoutCompactness := p100_l54

abbrev RationalCopy := ↥(range ((↑) : ℚ → ℝ))

theorem p105_l19 : CompactSpace (OnePoint RationalCopy) ∧ T1Space (OnePoint RationalCopy) ∧
    ∃ U : Set (OnePoint RationalCopy), IsOpen U ∧ ¬ LocallyCompactSpace U := by
  let inclusion := ((↑) : RationalCopy → OnePoint RationalCopy)
  refine ⟨inferInstance,inferInstance,range inclusion,OnePoint.isOpen_range_coe,fun localSpace => ?_⟩
  exact p104_l51.2 (OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph.locallyCompactSpace_iff.mpr
    localSpace)
abbrev CompactTOneWithNonlocallyCompactOpenPart := p105_l19

theorem p104_l47 : CompactSpace (OnePoint RationalCopy) ∧
    ¬ LocallyCompactSpace (OnePoint RationalCopy) := by
  obtain ⟨compact,_,U,opened,failure⟩ := p105_l19
  exact ⟨compact,fun localSpace => failure (theorem_5_4_12 opened)⟩
abbrev CompactSpaceWithoutCompactNeighborhoodBases := p104_l47

theorem p104_l42 (X : Type*) [TopologicalSpace X] (separation : T2Space X ∨ RegularSpace X) :
    (LocallyCompactSpace X ↔ WeaklyLocallyCompactSpace X) ∧
    (LocallyCompactSpace X ↔ ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsCompact (closure U)) ∧
    (LocallyCompactSpace X ↔ ∀ x : X, ∀ N ∈ 𝓝 x, ∃ U : Set X,
      IsOpen U ∧ x ∈ U ∧ closure U ⊆ N ∧ IsCompact (closure U)) ∧
    (WeaklyLocallyCompactSpace (OnePoint RationalCopy) ∧
      ¬ LocallyCompactSpace (OnePoint RationalCopy)) := by
  haveI : R1Space X := by rcases separation with hausdorff | regular <;> infer_instance
  refine ⟨⟨fun strong => by infer_instance,fun weak => by infer_instance⟩,
    ⟨fun strong => exists_isOpen_mem_isCompact_closure,?_⟩,⟨?_,?_⟩,inferInstance,p104_l47.2⟩
  · intro neighborhoods
    haveI : WeaklyLocallyCompactSpace X := by
      constructor
      intro x
      obtain ⟨U,opened,member,compact⟩ := neighborhoods x
      exact ⟨closure U,compact,mem_of_superset (opened.mem_nhds member) subset_closure⟩
    infer_instance
  · intro strong x N near
    obtain ⟨K,⟨around,compact,closed⟩,inside⟩ :=
      (isCompact_isClosed_basis_nhds x).mem_iff.mp near
    have bound : closure (interior K) ⊆ K := closure_minimal interior_subset closed
    exact ⟨_,isOpen_interior,mem_interior_iff_mem_nhds.mpr around,bound.trans inside,
      compact.of_isClosed_subset isClosed_closure bound⟩
  · intro basis
    constructor
    intro x N near
    obtain ⟨U,opened,member,inside,compact⟩ := basis x N near
    exact ⟨_,mem_of_superset (opened.mem_nhds member) subset_closure,inside,compact⟩
abbrev LocalCompactnessConventionsAndStrictExample := p104_l42

private theorem onePointKC (X : Type*) [TopologicalSpace X] [T2Space X]
    [FirstCountableTopology X] : CompactSetsClosed (OnePoint X) := by
  intro K compact
  let inclusion := ((↑) : X → OnePoint X)
  have pullback {A : Set (OnePoint X)} (small : IsCompact A) (finitePart : ∞ ∉ A) :
      IsCompact (inclusion ⁻¹' A) := by
    apply OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' small
    intro y member
    by_contra outside
    exact finitePart (OnePoint.notMem_range_coe_iff.mp outside ▸ member)
  by_cases includesInfinity : ∞ ∈ K
  · apply (OnePoint.isClosed_iff_of_mem includesInfinity).mpr
    apply IsSeqClosed.isClosed
    intro sequence x inside converges
    let trace := insert x (range sequence)
    have small : IsCompact trace := problem_5_4_1 converges
    have closed : IsClosed (inclusion '' trace) :=
      OnePoint.isClosed_image_coe.mpr ⟨small.isClosed,small⟩
    have captured := pullback (compact.inter_right closed)
      (fun member => OnePoint.infty_notMem_image_coe member.2)
    have limit := captured.isClosed.mem_of_tendsto converges (Eventually.of_forall fun n =>
      ⟨inside n,mem_image_of_mem inclusion (show sequence n ∈ trace from .inr (mem_range_self n))⟩)
    exact limit.1
  · have small := pullback compact includesInfinity
    exact (OnePoint.isClosed_iff_of_notMem includesInfinity).mpr ⟨small.isClosed,small⟩

theorem p104_l23 : MaximalCompact (inferInstance : TopologicalSpace (OnePoint RationalCopy)) ∧
    ¬ T2Space (OnePoint RationalCopy) :=
  ⟨p104_l24_forward _ inferInstance (onePointKC _),
    fun separated => p104_l47.2 theorem_5_4_11_b⟩
abbrev MaximalCompactNonHausdorffExtension := p104_l23

end Wilansky.TopologyForAnalysis.Chapter05
