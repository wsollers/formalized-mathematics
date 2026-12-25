import Wilansky.TopologyForAnalysis.Chapter06.SeparatedQuotients

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter06
open Topology TopologicalSpace Set Function
variable {I : Type*} {A : I → Type*} [∀ i, TopologicalSpace (A i)]
  [∀ i, Nonempty (A i)] (i : I)
theorem problem_6_7_102_connected [PreconnectedSpace (∀ i, A i)] :
    PreconnectedSpace (A i) := by
  apply preconnectedSpace_iff_univ.mpr
  rw [← (p117_l13 (A := A) i).range_eq]
  exact isPreconnected_range (continuous_apply _)
abbrev ConnectedProductConnectedFactors := @problem_6_7_102_connected
theorem problem_6_7_102_lindelof [LindelofSpace (∀ i, A i)] : LindelofSpace (A i) :=
  LindelofSpace.of_continuous_surjective (continuous_apply i) (p117_l13 (A := A) i)
abbrev LindelofProductLindelofFactors := @problem_6_7_102_lindelof
theorem problem_6_7_102_compact [CompactSpace (∀ i, A i)] : CompactSpace (A i) :=
  (p117_l13 (A := A) i).compactSpace (continuous_apply _)
abbrev CompactProductCompactFactors := @problem_6_7_102_compact
theorem problem_6_7_102_countablyCompact [CountablyCompactSpace (∀ i, A i)] :
    CountablyCompactSpace (A i) := by
  apply isCountablyCompact_univ_iff.mp
  rw [← (p117_l13 (A := A) i).range_eq,← image_univ]
  exact CountablyCompactSpace.isCountablyCompact_univ.image (continuous_apply i)
abbrev CountablyCompactProductCountablyCompactFactors := @problem_6_7_102_countablyCompact
theorem problem_6_7_102_local [LocallyCompactSpace (∀ i, A i)] : LocallyCompactSpace (A i) :=
  localCompactImage (continuous_apply i) (isOpenMap_eval i) (p117_l13 (A := A) i)
abbrev LocallyCompactProductLocallyCompactFactors := @problem_6_7_102_local

private def chosenPoint (A : I → Type*) [∀ i, Nonempty (A i)] (j : I) : A j :=
  Classical.choice inferInstance
private theorem embeds : ∃ g : A i → ∀ j, A j, IsEmbedding g := by
  classical
  exact ⟨_,example_6_6_3 (chosenPoint A) i⟩
theorem problem_6_7_102_t1 [T1Space (∀ i, A i)] : T1Space (A i) :=
  (embeds (A := A) i).choose_spec.t1Space
abbrev TOneProductTOneFactors := @problem_6_7_102_t1
theorem problem_6_7_102_t2 [T2Space (∀ i, A i)] : T2Space (A i) :=
  (embeds (A := A) i).choose_spec.t2Space
abbrev HausdorffProductHausdorffFactors := @problem_6_7_102_t2
theorem problem_6_7_102_regular [RegularSpace (∀ i, A i)] : RegularSpace (A i) :=
  (embeds (A := A) i).choose_spec.isInducing.regularSpace
abbrev RegularProductRegularFactors := @problem_6_7_102_regular
theorem problem_6_7_102_cr [CompletelyRegularSpace (∀ i, A i)] : CompletelyRegularSpace (A i) :=
  (embeds (A := A) i).choose_spec.isInducing.completelyRegularSpace
abbrev CompletelyRegularProductCompletelyRegularFactors := @problem_6_7_102_cr
theorem problem_6_7_102_normal [NormalSpace (∀ i, A i)] : NormalSpace (A i) := by
  obtain ⟨S,retract,⟨e⟩⟩ := problem_6_6_3 (chosenPoint A) i
  haveI := Chapter04.problem_4_3_7 retract
  exact e.normalSpace
abbrev NormalProductNormalFactors := @problem_6_7_102_normal
theorem problem_6_7_102_first [FirstCountableTopology (∀ i, A i)] : FirstCountableTopology (A i) :=
  (embeds (A := A) i).choose_spec.firstCountableTopology
abbrev FirstCountableProductFirstCountableFactors := @problem_6_7_102_first
theorem problem_6_7_102_second [SecondCountableTopology (∀ i, A i)] : SecondCountableTopology (A i) :=
  (embeds (A := A) i).choose_spec.secondCountableTopology
abbrev SecondCountableProductSecondCountableFactors := @problem_6_7_102_second
theorem problem_6_7_102_metric [MetrizableSpace (∀ i, A i)] : MetrizableSpace (A i) :=
  (embeds (A := A) i).choose_spec.metrizableSpace
abbrev MetrizableProductMetrizableFactors := @problem_6_7_102_metric

end Wilansky.TopologyForAnalysis.Chapter06
