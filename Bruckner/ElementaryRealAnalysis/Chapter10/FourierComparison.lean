import Bruckner.ElementaryRealAnalysis.Chapter10.Fejer
import Bruckner.ElementaryRealAnalysis.Chapter10.FourierDivergence

namespace Bruckner.ElementaryRealAnalysis.Chapter10

open Filter Real
open scoped Topology

theorem p656_l04 :
    ∃ f : ℝ → ℝ, Continuous f ∧ Function.Periodic f (2 * π) ∧
      Chapter09.UniformLimitOn (FejerMean f) f Set.univ ∧
      ∀ᶠ x in residual ℝ, ∀ l : ℝ, ¬ Tendsto (fun n => FourierPartial f n x) atTop (𝓝 l) := by
  obtain ⟨f, hc, hp, _, hd⟩ := p655_l31
  exact ⟨f, hc, hp, fejerPeriodic hc hp, hd.mono fun _ hx => hx.2⟩

abbrev UniformCesaroRecoveryDespiteResidualFourierDivergence := p656_l04

end Bruckner.ElementaryRealAnalysis.Chapter10
