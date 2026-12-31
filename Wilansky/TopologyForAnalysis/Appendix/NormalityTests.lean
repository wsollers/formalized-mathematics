import Wilansky.TopologyForAnalysis.Appendix.CompactTests
import Wilansky.TopologyForAnalysis.Appendix.NeighborhoodCriteria
import Wilansky.TopologyForAnalysis.Appendix.TopologyChanges
import Wilansky.TopologyForAnalysis.Chapter05.Countability
import Wilansky.TopologyForAnalysis.Chapter05.Reversibility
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

theorem p378_l82 :
    letI : TopologicalSpace ℕ := .cofinite
    LocallyCompactSpace ℕ ∧ LindelofSpace (WeakSpace ℝ C₀(ℕ, ℝ)) ∧
      ¬ PseudoMetrizableSpace ℕ := by
  letI : TopologicalSpace ℕ := .cofinite
  letI : CompactSpace ℕ := p378_l46.2.2.1
  refine ⟨p378_l46.2.1,?_,p378_l46.2.2.2⟩
  let unit : C₀(ℕ, ℝ) :=
    { toFun := fun _ => 1
      continuous_toFun := continuous_const
      zero_at_infty' := by simp }
  have constants : Continuous (fun r : ℝ => r • unit) := continuous_id.smul continuous_const
  have onto : Function.Surjective (fun r : ℝ => r • unit) := by
    intro f
    refine ⟨f 0,ZeroAtInftyContinuousMap.ext fun n => ?_⟩
    change f 0 * 1 = f n
    exact (mul_one _).trans (problem_5_1_209 (map := fun k => f k) f.continuous_toFun 0 n)
  exact LindelofSpace.of_continuous_surjective (Chapter12.p288_l47.comp constants)
    ((toWeakSpace ℝ C₀(ℕ, ℝ)).surjective.comp onto)
abbrev WeakLindelofFunctionsNeedNotGivePseudometrizableDomain := p378_l82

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
