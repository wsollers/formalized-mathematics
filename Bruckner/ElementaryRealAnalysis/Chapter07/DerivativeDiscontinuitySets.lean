import Bruckner.ElementaryRealAnalysis.Chapter06.CantorGeometry
import Bruckner.ElementaryRealAnalysis.Chapter07.CantorDerivative
import Bruckner.ElementaryRealAnalysis.Chapter09.BaireContinuity
import Bruckner.ElementaryRealAnalysis.Chapter09.PompeiuInverse

/-! §7.4. Large sets of derivative discontinuities and their limitation. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Set

theorem p444_l19 :
    ∃ g : ℝ → ℝ, Differentiable ℝ g ∧
      cantorSet ⊆ {x | ¬ ContinuousAt (deriv g) x} ∧
      {x | ¬ ContinuousAt (deriv g) x}.Infinite := by
  obtain ⟨hs, ⟨hne, hp⟩, hnd, _⟩ := Chapter06.p385_l15
  have hc : Chapter06.IsRealCantorSet cantorSet :=
    ⟨hne, isCompact_Icc.isBounded.subset hs, hp, hnd⟩
  obtain ⟨g, hd, h⟩ := cantorPatch_exists hc hs
  have hsub : cantorSet ⊆ {x | ¬ ContinuousAt (deriv g) x} :=
    fun x hx hcx => (h x hx).2.2 hcx.continuousWithinAt
  exact ⟨g, hd, hsub, Chapter04.exercise_4_6_5.1.mono hsub⟩

abbrev DerivativeDiscontinuousThroughoutTheTernaryCantorSet := p444_l19

abbrev p444_l23 := Chapter09.pompeiuDenseDiscontinuities
abbrev DenseDerivativeDiscontinuitiesOnAnOpenInterval := p444_l23

theorem p444_l32 {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Ioo a b)) :
    ∃ x ∈ Ioo a b, ContinuousAt (deriv f) x := by
  letI : Nonempty (Ioo a b) := (nonempty_Ioo.mpr hab).to_subtype
  obtain ⟨x, hx⟩ := (Chapter09.corollary_9_40 hf).2.nonempty
  exact ⟨x.val, x.property, hx⟩

abbrev ARealDerivativeCannotBeDiscontinuousEverywhere := @p444_l32

end Bruckner.ElementaryRealAnalysis.Chapter07
