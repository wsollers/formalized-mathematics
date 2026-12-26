import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Equicontinuity

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter06

variable {ι X : Type*} [MetricSpace X] {F : ι → X → ℂ}

abbrev definition_6_1_3 (F : ι → X → ℂ) (x : X) := EquicontinuousAt F x
abbrev CommonModulusAt := @definition_6_1_3
abbrev p150_l11 (F : ι → X → ℂ) := Equicontinuous F
abbrev Equicontinuity := @p150_l11
abbrev p150_l12 (F : ι → X → ℂ) := UniformEquicontinuous F
abbrev GlobalModulus := @p150_l12

theorem p150_l07 (x : X) : CommonModulusAt F x ↔
    ∀ ε > 0, ∃ δ > 0, ∀ y, dist x y < δ → ∀ i, ‖F i x-F i y‖ < ε := by
  simp only [CommonModulusAt,definition_6_1_3,Metric.equicontinuousAt_iff,
    dist_comm x,dist_eq_norm (F _ _)]
abbrev CommonRadiusTest := @p150_l07

/-- In the uniform condition one radius works for all base points and
all members of the family. The range metric is the complex modulus. -/
theorem p150_l13 : GlobalModulus F ↔
    ∀ ε > 0, ∃ δ > 0, ∀ x y, dist x y < δ → ∀ i, ‖F i x-F i y‖ < ε := by
  unfold GlobalModulus p150_l12
  rw [Metric.uniformEquicontinuous_iff]
  simp only [dist_eq_norm (F _ _)]
abbrev UniformRadiusTest := @p150_l13

end Lebl.GuideToCultivatingComplexAnalysis.Chapter06
