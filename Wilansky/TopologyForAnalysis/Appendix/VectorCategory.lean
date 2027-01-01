import Wilansky.TopologyForAnalysis.Chapter08.Hemicompact
import Wilansky.TopologyForAnalysis.Chapter09.Category
import Wilansky.TopologyForAnalysis.Chapter12.VectorSpaces
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Baire.CompleteMetrizable

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Topology TopologicalSpace Chapter08 Chapter09 Chapter12

private theorem sequenceDimension : ¬ FiniteDimensional ℝ (ℕ → ℝ) := by
  intro finite
  exact Module.Finite.not_linearIndependent_of_infinite _ (Pi.linearIndependent_single_one ℕ ℝ)

-- Section 12.4 allows the indiscrete vector topology (Problem 2).
-- Its whole carrier is compact and has nonempty interior.
theorem p386_l22_counterexample :
    letI : TopologicalSpace (ℕ → ℝ) := ⊤
    VectorTopology (E := ℕ → ℝ) ⊤ ∧ ¬ FiniteDimensional ℝ (ℕ → ℝ) ∧
      IsCompact (univ : Set (ℕ → ℝ)) ∧ ¬ IsNowhereDense (univ : Set (ℕ → ℝ)) := by
  letI : TopologicalSpace (ℕ → ℝ) := ⊤
  haveI : IndiscreteTopology (ℕ → ℝ) := ⟨rfl⟩
  exact ⟨problem_12_4_2,sequenceDimension,isCompact_univ,by simp [IsNowhereDense]⟩
abbrev IndiscreteVectorSpaceRefutesCompactNowhereDensity := p386_l22_counterexample

theorem p354_l46_counterexample :
    letI : TopologicalSpace (ℕ → ℝ) := ⊤
    VectorTopology (E := ℕ → ℝ) ⊤ ∧ ¬ FiniteDimensional ℝ (ℕ → ℝ) ∧
      SigmaCompactSpace (ℕ → ℝ) ∧ SecondInItself (ℕ → ℝ) := by
  letI : TopologicalSpace (ℕ → ℝ) := ⊤
  haveI : IndiscreteTopology (ℕ → ℝ) := ⟨rfl⟩
  exact ⟨problem_12_4_2,sequenceDimension,inferInstance,theorem_9_3_4⟩
abbrev IndiscreteInfiniteVectorSpaceIsCompactAndSecondCategory := p354_l46_counterexample

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

-- `[T2Space E]` added because of Errata Wilansky-093.
theorem p386_l22_corrected [T2Space E] (infinite : ¬ FiniteDimensional ℝ E)
    {K : Set E} (compact : IsCompact K) : IsNowhereDense K := by
  rw [compact.isClosed.isNowhereDense_iff]
  apply eq_empty_iff_forall_notMem.mpr
  intro x inside
  haveI := compact.locallyCompactSpace_of_mem_nhds_of_addGroup
    (mem_interior_iff_mem_nhds.mp inside)
  exact infinite (FiniteDimensional.of_locallyCompactSpace ℝ)
abbrev CompactSetsNowhereDenseInInfiniteHausdorffVectorSpaces := @p386_l22_corrected

-- `[T2Space E]` added because of Errata Wilansky-093.
theorem p354_l46_corrected [T2Space E] (infinite : ¬ FiniteDimensional ℝ E)
    (cover : SigmaCompactSpace E) : ¬ SecondInItself E := by
  obtain ⟨K,compact,full⟩ := SigmaCompactSpace_iff_exists_compact_covering.mp cover
  have small := isMeagre_iUnion fun n => (p386_l22_corrected infinite (compact n)).isMeagre
  rw [full] at small
  exact fun large => large.elim (fun empty => empty.false 0) (fun substantial => substantial small)
abbrev SigmaCompactInfiniteHausdorffVectorSpacesAreMeagre := @p354_l46_corrected

theorem p354_l48 [T2Space E] (basis : Module.Basis ℕ ℝ E) : ¬ SecondInItself E := by
  have infinite : ¬ FiniteDimensional ℝ E := by
    intro finite
    exact Module.Finite.not_linearIndependent_of_infinite _ basis.linearIndependent
  apply p354_l46_corrected infinite
  let layer (s : Finset ℕ) (c : s → ℝ) := ∑ i : s, c i • basis i.val
  have cover : (⋃ s, range (layer s)) = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro x
    let s := (basis.repr x).support
    refine ⟨s,fun i => basis.repr x i.val,?_⟩
    have expansion := basis.linearCombination_repr x
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at expansion
    exact (Finset.sum_attach s (fun i => basis.repr x i • basis i)).trans expansion
  apply isSigmaCompact_univ_iff.mp
  rw [← cover]
  exact isSigmaCompact_iUnion _ fun s => isSigmaCompact_range
    (show Continuous (layer s) from continuous_finsetSum _ fun i _ =>
      (continuous_apply i).smul continuous_const)
abbrev CountableHamelBasisForcesFirstCategory := @p354_l48

private theorem noCompactExhaustion [IsCompletelyMetrizableSpace E]
    (infinite : ¬ FiniteDimensional ℝ E) : ¬ SigmaCompactSpace E :=
  fun cover => p354_l46_corrected infinite cover theorem_9_3_4

theorem p363_l55 [IsCompletelyMetrizableSpace E] (infinite : ¬ FiniteDimensional ℝ E) :
    ¬ Hemicompact E :=
  fun cobase => noCompactExhaustion infinite (problem_8_1_112_a cobase)
abbrev InfiniteCompletelyMetrizableVectorSpacesAreNotHemicompact := @p363_l55

theorem p376_l65 :
    VectorTopology (E := ℕ → ℝ) inferInstance ∧ ¬ FiniteDimensional ℝ (ℕ → ℝ) ∧
      IsCompletelyMetrizableSpace (ℕ → ℝ) ∧ ¬ SigmaCompactSpace (ℕ → ℝ) :=
  ⟨⟨inferInstance,inferInstance⟩,sequenceDimension,inferInstance,noCompactExhaustion sequenceDimension⟩
abbrev RealSequenceProductHasNoCountableCompactCover := p376_l65

theorem p376_l41 :
    VectorTopology (E := ℕ → ℝ) inferInstance ∧ T4Space (ℕ → ℝ) ∧
      ¬ SigmaCompactSpace (ℕ → ℝ) :=
  ⟨p376_l65.1,inferInstance,p376_l65.2.2.2⟩
abbrev NormalHausdorffVectorSpaceWithoutCompactExhaustion := p376_l41

end Wilansky.TopologyForAnalysis.Appendix
