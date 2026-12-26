import Wilansky.TopologyForAnalysis.Chapter14.Punctures
import Wilansky.TopologyForAnalysis.Chapter05.LocalCompactness
import Wilansky.TopologyForAnalysis.Chapter08.Saturation

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace Chapter05 Chapter08 Chapter14

theorem p386_l32 {X : Type*} [TopologicalSpace X] {S Y : Set X}
    (noAccumulation : ∀ x ∈ Sᶜ, ¬ AccPt x (𝓟 Y)) :
    closure Y ⊆ Y ∪ S := by
  intro x adherent
  by_cases member : x ∈ Y
  · exact .inl member
  right
  by_contra outside
  apply noAccumulation x outside
  rw [accPt_principal_iff_clusterPt,← mem_closure_iff_clusterPt]
  have same : Y \ {x} = Y := by
    ext y
    exact ⟨fun hit => hit.1,fun hit => ⟨hit,fun same => member ((show y = x from same) ▸ hit)⟩⟩
  rwa [same]
abbrev ClosureEscapesOnlyIntoDeletedPoints := @p386_l32

theorem p386_l30 {S : Set (Beta ℕ)} (small : S.Countable) : IsCountablyCompact Sᶜ := by
  haveI := (example_14_1_1 (X := ℕ)).1
  apply isCountablyCompact_iff_infinite_subset_has_accPt.mpr
  intro B _ large
  obtain ⟨Y,inside,few,infinite⟩ := large.exists_subset_countable_infinite
  by_contra! absent
  have bound : closure Y ⊆ Y ∪ S := p386_l32 fun x outside accumulates =>
    absent x outside (accumulates.mono (principal_mono.mpr inside))
  exact (problem_14_1_107 _ isClosed_closure.isCompact).elim
    (fun finite => infinite (finite.subset subset_closure))
    (fun numerous => numerous ((few.union small).mono bound))
abbrev CountableDeletionsFromBetaNaturalsCountablyCompact := @p386_l30

theorem p386_l34 {S : Set (Beta ℕ)} (small : S.Countable) (large : S.Infinite)
    (outside : S ⊆ (range eta)ᶜ) : ¬ LocallyCompactSpace ↥(Sᶜ) := by
  intro localStructure
  haveI := (example_14_1_1 (X := ℕ)).1
  have dense : Dense Sᶜ := Dense.mono (show range eta ⊆ Sᶜ from
    fun _ original removed => outside removed original) etaDense
  have closed : IsClosed S := isOpen_compl_iff.mp (theorem_5_4_13 dense)
  exact (problem_14_1_107 _ closed.isCompact).elim large (fun numerous => numerous small)
abbrev InfiniteCountableRemainderDeletionLosesLocalCompactness := @p386_l34

theorem p367_l54 :
    ∃ S : Set (Beta ℕ), S.Countable ∧ S.Infinite ∧ S ⊆ (range eta)ᶜ ∧
      CountablyCompactSpace ↥(Sᶜ) ∧ T35Space ↥(Sᶜ) ∧ ¬ LocallyCompactSpace ↥(Sᶜ) := by
  have many : (range (eta (X := ℕ)))ᶜ.Infinite := by
    intro finite
    haveI := finite.to_subtype
    obtain ⟨z,outside⟩ := betaNatOutside
    exact ((problem_8_3_202_criterion _).mp problem_8_3_202_nat).2
      ⟨z,outside⟩ (isOpen_discrete _)
  obtain ⟨S,outside,small,large⟩ := many.exists_subset_countable_infinite
  exact ⟨S,small,large,outside,isCountablyCompact_iff_countablyCompactSpace.mp (p386_l30 small),
    inferInstance,p386_l34 small large outside⟩
abbrev CountablyCompactTychonoffDeletionNotLocallyCompact := p367_l54

end Wilansky.TopologyForAnalysis.Appendix
