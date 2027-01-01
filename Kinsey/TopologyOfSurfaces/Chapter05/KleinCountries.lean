import Kinsey.TopologyOfSurfaces.Chapter05.TorusMeshes
import Kinsey.TopologyOfSurfaces.Chapter05.ProjectiveCountries

/-! Maps drawn on the Klein bottle and the torus from their smallest triangulations. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter03 Chapter04 Set Function

/-- Exercise 5.18: a map of eight countries on the Klein bottle which needs six colors. -/
theorem exercise_5_18 :
    ∃ U : Fin 8 → Set KleinBottle,
      (∀ v, IsOpen (U v) ∧ IsPathConnected (U v)) ∧
      (∀ a b, a ≠ b → Disjoint (U a) (U b)) ∧
      (⋃ v, closure (U v)) = univ ∧
      (∀ a b, (contacts twistedEight).Adj a b ↔ a ≠ b ∧
        ∃ g : unitInterval → KleinBottle, Continuous g ∧ Injective g ∧
          ∀ t, g t ∈ closure (U a) ∩ closure (U b)) ∧
      ∀ k, (contacts twistedEight).Colorable k → 6 ≤ k := by
  obtain ⟨e⟩ := twistedEight_klein
  obtain ⟨U,h₁,h₂,h₃,h₄⟩ := DualCountries.drawn e (by decide) (by decide)
  exact ⟨U,h₁,h₂,h₃,h₄,fun _ => exercise_5_18_incidence⟩
abbrev KleinMapNeedingSixColors := exercise_5_18

/-- Seven mutually adjacent countries on the torus: the lower bound in Theorem 5.22. -/
theorem seven_countries :
    ∃ U : Fin 7 → Set Torus,
      (∀ v, IsOpen (U v) ∧ IsPathConnected (U v)) ∧
      (∀ a b, a ≠ b → Disjoint (U a) (U b)) ∧
      (⋃ v, closure (U v)) = univ ∧
      (∀ a b, a ≠ b → ∃ g : unitInterval → Torus, Continuous g ∧ Injective g ∧
          ∀ t, g t ∈ closure (U a) ∩ closure (U b)) := by
  obtain ⟨e⟩ := cyclicSeven_torus
  obtain ⟨U,h₁,h₂,h₃,h₄⟩ := DualCountries.drawn e (by decide) (by decide)
  have full : ∀ a b : Fin 7, a ≠ b → ∃ i, a ∈ cyclicSeven i ∧ b ∈ cyclicSeven i := by decide
  exact ⟨U,h₁,h₂,h₃,fun a b ne => ((h₄ a b).mp ⟨ne,full a b ne⟩).2⟩

end Kinsey.TopologyOfSurfaces.Chapter05
