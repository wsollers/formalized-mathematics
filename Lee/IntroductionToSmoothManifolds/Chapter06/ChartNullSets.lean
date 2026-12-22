import Mathlib.MeasureTheory.Measure.MeasureSpace

noncomputable section
namespace Lee.IntroductionToSmoothManifolds.Chapter06

open MeasureTheory Set

variable {M E ι : Type*} [MeasurableSpace E]

def p146_l15 (μ : Measure E) (U : ι → Set M) (φ : ι → M → E) (A : Set M) : Prop :=
  ∀ i, μ (φ i '' (A ∩ U i)) = 0
abbrev NullInCharts := @p146_l15

theorem exercise_6_7 {μ : Measure E} {U : ι → Set M} {φ : ι → M → E}
    {κ : Type*} [Countable κ] {A : κ → Set M} (h : ∀ k, p146_l15 μ U φ (A k)) :
    p146_l15 μ U φ (⋃ k, A k) := by
  intro i
  refine measure_mono_null ?_ (measure_iUnion_null (fun k => h k i))
  rintro _ ⟨x, ⟨hx, hu⟩, rfl⟩
  obtain ⟨k, hk⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨k, x, ⟨hk, hu⟩, rfl⟩
abbrev CountableUnionNullInCharts := @exercise_6_7

end Lee.IntroductionToSmoothManifolds.Chapter06
