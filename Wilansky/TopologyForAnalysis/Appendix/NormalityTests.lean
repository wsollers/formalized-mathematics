import Wilansky.TopologyForAnalysis.Appendix.CompactTests
import Wilansky.TopologyForAnalysis.Appendix.NeighborhoodCriteria
import Wilansky.TopologyForAnalysis.Appendix.TopologyChanges
import Wilansky.TopologyForAnalysis.Chapter05.Countability
import Wilansky.TopologyForAnalysis.Chapter12.NullSequences

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Topology TopologicalSpace Chapter05 Chapter08
open scoped ZeroAtInfty

-- The separation argument works for either topology on C₀. In the weak
-- topology it is the additive group, not the norm metric, giving regularity.
theorem p370_l29 (X : Type*) [TopologicalSpace X] :
    (LindelofSpace (WeakSpace ℝ C₀(X, ℝ)) → NormalSpace (WeakSpace ℝ C₀(X, ℝ))) ∧
    (LindelofSpace C₀(X, ℝ) → NormalSpace C₀(X, ℝ)) :=
  ⟨fun _ => theorem_5_3_5.1,fun _ => theorem_5_3_5.1⟩
abbrev LindelofFunctionsVanishingAtInfinityNormal := p370_l29

theorem p370_l89_counterexample :
    letI : TopologicalSpace ℕ := .cofinite
    T1Space ℕ ∧ Hemicompact ℕ ∧ ¬ NormalSpace (CompactCoherentification ℕ) := by
  letI : TopologicalSpace ℕ := .cofinite
  letI : CompactSpace ℕ := p378_l46.2.2.1
  letI : LocallyCompactSpace ℕ := p378_l46.2.1
  refine ⟨p378_l46.1,p363_l13,fun normal => ?_⟩
  let e : ℕ ≃ₜ CompactCoherentification ℕ := CompactCoherentification.homeo
  exact p370_l59.2 (p370_l94 e.isEmbedding.isInducing e.surjective)
abbrev CofiniteCompactRefinementNotNormal := p370_l89_counterexample

end Wilansky.TopologyForAnalysis.Appendix
