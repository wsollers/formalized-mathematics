import Wilansky.TopologyForAnalysis.Appendix.CountabilityTransfers
import Wilansky.TopologyForAnalysis.Appendix.MetricCovers
import Wilansky.TopologyForAnalysis.Chapter14.WeakPowers

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Topology TopologicalSpace

theorem p366_l44 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (para : Chapter10.RegularParacompact (WeakSpace ℝ E)) :
    LindelofSpace (WeakSpace ℝ E) := by
  apply p366_l46 para
  intro M metric f continuous onto
  apply p379_l13
  intro S U disjoint opened inhabited
  apply countable_coe_iff.mp
  refine Chapter14.weakDisjointOpens (fun a : S => f ⁻¹' U a) (fun a =>
    (opened a a.property).preimage continuous) ?_ ?_
  · intro a
    obtain ⟨y,hy⟩ := inhabited a a.property
    obtain ⟨x,rfl⟩ := onto y
    exact ⟨x,hy⟩
  intro a b different
  exact disjoint_left.mpr fun _ ha hb =>
    disjoint_left.mp (disjoint a.property b.property (fun h => different (Subtype.ext h))) ha hb
abbrev ParacompactWeakBanachSpaceLindelof := @p366_l44

end Wilansky.TopologyForAnalysis.Appendix
