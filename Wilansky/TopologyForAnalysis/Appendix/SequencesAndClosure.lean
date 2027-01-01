import Wilansky.TopologyForAnalysis.Appendix.Witnesses
import Wilansky.TopologyForAnalysis.Chapter08.LocalProperties
import Wilansky.TopologyForAnalysis.Chapter08.Escaping
import Wilansky.TopologyForAnalysis.Chapter14.Sequences
import Mathlib.Topology.Connected.LocallyConnected

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace Chapter02 Chapter03 Chapter04 Chapter05 Chapter08

theorem p358_l23_counterexample :
    PreconnectedSpace Unit ∧ ¬ PreconnectedSpace (OnePoint Unit) := by
  refine ⟨inferInstance,fun connected => ?_⟩
  exact univ_nonempty.ne_empty
    (problem_8_1_127_clopen.mp connected univ isClopen_univ isCompact_univ)
abbrev CompactSingletonDisconnectsAtInfinity := p358_l23_counterexample

-- `[NoncompactSpace X]` added because of Errata Wilansky-095.
theorem p358_l23_corrected {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    [NoncompactSpace X] : PreconnectedSpace (OnePoint X) := by
  apply problem_8_1_127_clopen.mpr
  intro S both compact
  exact (isClopen_iff.mp both).resolve_right fun full =>
    not_compactSpace_iff.mpr inferInstance (isCompact_univ_iff.mp (full ▸ compact))
abbrev ConnectedNoncompactSourceHasConnectedExtension := @p358_l23_corrected

theorem p358_l19 : @PreconnectedSpace Bool ⊤ ∧ ¬ @PreconnectedSpace Bool ⊥ := by
  letI : TopologicalSpace Bool := ⊥
  letI : DiscreteTopology Bool := ⟨rfl⟩
  exact ⟨p358_l29 Bool,fun connected => (p088_l62.mpr connected) p360_l17⟩
abbrev RefiningIndiscreteCanDisconnect := p358_l19

theorem p368_l41 : ¬ LocallyConnectedSpace ℚ := by
  intro localStructure
  have singleton := isOpen_connectedComponent (x := (0 : ℚ))
  rw [connectedComponent_eq_singleton] at singleton
  exact not_isOpen_singleton _ singleton
abbrev RationalLineNotLocallyConnected := p368_l41

theorem p368_l42 : ¬ LocallyConnectedSpace (OnePoint RationalCopy) := by
  intro localStructure
  haveI : LocallyConnectedSpace RationalCopy :=
    OnePoint.isOpenEmbedding_coe.locallyConnectedSpace
  haveI : TotallyDisconnectedSpace RationalCopy := problem_8_1_127_rationals.2
  haveI : DiscreteTopology RationalCopy := discreteTopology_iff_isOpen_singleton.mpr fun x => by
    rw [← connectedComponent_eq_singleton x]
    exact isOpen_connectedComponent
  haveI : Countable RationalCopy := (countable_range ((↑) : ℚ → ℝ)).to_subtype
  exact problem_8_1_112_c.2 p363_l07
abbrev RationalOnePointExtensionNotLocallyConnected := p368_l42

theorem p361_l22 : TotallyDisconnectedSpace ℚ ∧ ZeroDimensional ℚ ∧
    ¬ ExtremallyDisconnected ℚ := by
  refine ⟨inferInstance,problem_5_3_102,fun extremal => ?_⟩
  haveI : DiscreteTopology ℚ := Chapter14.theorem_14_1_5_b
  exact not_isOpen_singleton (0 : ℚ) (isOpen_discrete _)
abbrev RationalClopenBasisWithoutOpenClosures := p361_l22

theorem p386_l19 : Homogeneous ↥(range reciprocal) := by
  classical
  let includeTerms : ↥(range reciprocal) → ↥ReciprocalSpace :=
    fun x => ⟨x.val,.inr x.property⟩
  have regular : Continuous includeTerms := continuous_subtype_val.subtype_mk _
  haveI : DiscreteTopology ↥(range reciprocal) := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    rintro ⟨_,⟨n,rfl⟩⟩
    have same : ({⟨reciprocal n,mem_range_self n⟩} : Set ↥(range reciprocal)) =
        includeTerms ⁻¹' {term n} := by
      ext y
      rw [mem_singleton_iff,mem_preimage,mem_singleton_iff,Subtype.ext_iff,Subtype.ext_iff]
      rfl
    rw [same]
    exact (p091_l31 n).2.preimage regular
  intro x y
  exact ⟨⟨Equiv.swap x y,continuous_of_discreteTopology,continuous_of_discreteTopology⟩,
    Equiv.swap_apply_left _ _⟩
abbrev PositiveReciprocalsHomogeneous := p386_l19

theorem p386_l19_a : closure (range reciprocal) = ReciprocalSpace := by
  apply Subset.antisymm
  · exact closure_minimal (subset_insert _ _) reciprocalLimit.isCompact_insert_range.isClosed
  · exact insert_subset (mem_closure_of_tendsto reciprocalLimit
      (Eventually.of_forall fun n => mem_range_self n)) subset_closure
abbrev ClosingReciprocalsAddsOnlyZero := p386_l19_a

theorem p386_l19_b : ¬ Homogeneous ↥ReciprocalSpace := by
  intro homogeneous
  obtain ⟨move,carries⟩ := homogeneous (term 0) tip
  have opened := move.isOpenMap _ (p091_l31 0).2
  rw [image_singleton,carries] at opened
  exact example_5_2_6.2 opened
abbrev ReciprocalLimitBreaksHomogeneity := p386_l19_b

theorem p364_l49 : ∃ S : Set ℝ, Homogeneous S ∧ ¬ Homogeneous ↥(closure S) := by
  refine ⟨range reciprocal,p386_l19,?_⟩
  rw [p386_l19_a]
  exact p386_l19_b
abbrev HomogeneousSubspaceCanLoseHomogeneityOnClosure := p364_l49

theorem p385_l85 : ∃ A B : Set ℝ, ZeroDimensional A ∧ ZeroDimensional B ∧
    A ∪ B = univ ∧ ¬ ZeroDimensional ℝ := by
  haveI : Countable ↥(range ((↑) : ℚ → ℝ)) := (countable_range _).to_subtype
  refine ⟨range ((↑) : ℚ → ℝ),Chapter01.IrrationalNumbers,problem_5_3_102,p385_l90,
    eq_univ_of_forall fun x => em (x ∈ range ((↑) : ℚ → ℝ)),fun basis => ?_⟩
  haveI := problem_5_2_111_a basis
  exact (p088_l62.mpr (inferInstance : PreconnectedSpace ℝ)) p360_l25
abbrev TwoClopenBasisPiecesCoverAConnectedLine := p385_l85

end Wilansky.TopologyForAnalysis.Appendix
