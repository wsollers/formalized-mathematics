import Wilansky.TopologyForAnalysis.Appendix.ClopenNeighborhoods
import Wilansky.TopologyForAnalysis.Appendix.OrdinalExamples
import Wilansky.TopologyForAnalysis.Chapter10.Infinity
import Mathlib.Topology.Instances.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Algebra.Group.Basic

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace Chapter02 Chapter05 Chapter10 Chapter14

theorem p361_l13 :
    let terms := range ((↑) : ℕ → OnePoint ℕ)
    IsOpen terms ∧ Dense terms ∧ DiscreteTopology terms ∧ ExtremallyDisconnected terms ∧
      ¬ ExtremallyDisconnected (OnePoint ℕ) := by
  intro terms
  haveI : DiscreteTopology terms :=
    isDiscrete_iff_discreteTopology.mp
      (OnePoint.isOpenEmbedding_coe (X := ℕ)).isInducing.isDiscrete_range
  refine ⟨OnePoint.isOpenEmbedding_coe.isOpen_range,OnePoint.denseRange_coe,
    inferInstance,⟨fun _ _ => isOpen_discrete _⟩,fun extremal => ?_⟩
  obtain ⟨n,equal⟩ := (theorem_14_1_5_a _ _ naturalEndpoint).exists
  exact OnePoint.coe_ne_infty n equal
abbrev DenseOpenDiscreteSequenceLosesOpenClosuresAtInfinity := p361_l13

theorem p361_l77 : ¬ ExtremallyDisconnected Plank := by
  intro extremal
  haveI : T2Space ClosedPlank := p342_l33.2
  have limit := ((heightContinuous ordinalZero).tendsto _).comp naturalEndpoint
  obtain ⟨n,equal⟩ := (theorem_14_1_5_a _ _ limit).exists
  exact OnePoint.coe_ne_infty n (congrArg (fun p : Plank => p.val.1) equal)
abbrev DeletedPlankDoesNotHaveOpenClosures := p361_l77

theorem p361_l89 :
    CompactSpace (OnePoint ℕ) ∧ MetrizableSpace (OnePoint ℕ) ∧
    TotallyDisconnectedSpace (OnePoint ℕ) ∧ ZeroDimensional (OnePoint ℕ) ∧
    SeparableSpace (OnePoint ℕ) ∧ Infinite (OnePoint ℕ) := by
  haveI : Countable (OnePoint ℕ) := inferInstanceAs (Countable (Option ℕ))
  haveI : Infinite (OnePoint ℕ) := Infinite.of_injective _ OnePoint.coe_injective
  have basis : ZeroDimensional (OnePoint ℕ) := problem_5_3_102
  exact ⟨inferInstance,problem_10_1_112.mpr ⟨inferInstance,inferInstance,inferInstance⟩,
    problem_5_2_111_a basis,basis,inferInstance,inferInstance⟩
abbrev InfiniteCompactMetricConvergentSequenceWithClopenBasis := p361_l89

theorem p361_l91 :
    CompactSpace (ℕ → ZMod 2) ∧ MetrizableSpace (ℕ → ZMod 2) ∧
    TotallyDisconnectedSpace (ℕ → ZMod 2) ∧ ZeroDimensional (ℕ → ZMod 2) ∧
    SeparableSpace (ℕ → ZMod 2) ∧ IsTopologicalAddGroup (ℕ → ZMod 2) ∧
    Infinite (ℕ → ZMod 2) := by
  let unitVector := fun n i : ℕ => if i = n then (1 : ZMod 2) else 0
  have faithful : Function.Injective unitVector := by
    intro m n equal
    by_contra different
    simpa [unitVector,different] using congrFun equal m
  have basis := p385_l46 (fun _ : ℕ => ZMod 2) fun _ => problem_5_3_102
  exact ⟨inferInstance,inferInstance,problem_5_2_111_a basis,basis,inferInstance,
    inferInstance,Infinite.of_injective unitVector faithful⟩
abbrev BinarySequenceGroupIsInfiniteCompactMetricWithClopenBasis := p361_l91

theorem p380_l32 {X ι : Type*} [TopologicalSpace X] [Finite ι] (pieces : ι → Set X)
    (_closed : ∀ i, IsClosed (pieces i)) (cover : ⋃ i, pieces i = univ)
    (small : ∀ i, IsSeqCompact (pieces i)) : SeqCompactSpace X := by
  apply isSeqCompact_univ_iff.mp
  intro terms _
  have visits : ∃ᶠ n in atTop, ∃ i, terms n ∈ pieces i :=
    (Eventually.of_forall fun n => iUnion_eq_univ_iff.mp cover (terms n)).frequently
  obtain ⟨i,often⟩ := frequently_exists.mp visits
  obtain ⟨x,_,subsequence⟩ := (small i).subseq_of_frequently_in often
  exact ⟨x,trivial,subsequence⟩
abbrev FiniteClosedSequentiallyCompactCover := @p380_l32

end Wilansky.TopologyForAnalysis.Appendix
