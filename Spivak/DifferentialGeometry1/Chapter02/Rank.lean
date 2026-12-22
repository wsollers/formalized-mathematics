import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Dimension.Finrank

noncomputable section
namespace Spivak.DifferentialGeometry1.Chapter02
open Function
open scoped Manifold ContDiff
variable {E F L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup L] [NormedSpace ℝ L]
  {H K P : Type*} [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace P]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K} {D : ModelWithCorners ℝ L P}
  {M N Z : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace Z]
  [ChartedSpace H M] [ChartedSpace K N] [ChartedSpace P Z]

/-- Model derivative in a chosen coordinate direction. -/
def p050_l04 (f : E → ℝ) (p v : E) := fderiv ℝ f p v
abbrev DirectionalPartial := @p050_l04

/-- Proposition 4 · Product rule after passing to the model. -/
theorem p054_l29 {f g : E → ℝ} {p : E} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    fderiv ℝ (f * g) p = f p • fderiv ℝ g p + g p • fderiv ℝ f p := fderiv_mul hf hg
abbrev ModelLeibniz := @p054_l29

/-- Rank of the differential, for use in finite dimensions. -/
def p055_l06 (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K) (f : M → N) (p : M) :=
  Module.finrank ℝ (LinearMap.range (mfderiv I J f p).toLinearMap)
abbrev DifferentialRank := @p055_l06

/-- The rank is less than the target dimension. -/
def p055_l11 (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K) (f : M → N) (p : M) : Prop :=
  DifferentialRank I J f p < Module.finrank ℝ F
abbrev CriticalPoint := @p055_l11

/-- Image of the set of critical points. -/
def p055_l13 (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K) (f : M → N) : Set N :=
  f '' {p | CriticalPoint I J f p}
abbrev CriticalValues := @p055_l13

/-- A value is regular precisely when every point over it is regular. -/
theorem p055_l14 (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K) (f : M → N) (q : N) :
    q ∉ CriticalValues I J f ↔ ∀ p, f p = q → ¬ CriticalPoint I J f p := by
  constructor
  · exact fun h p hp hc => h ⟨p, hc, hp⟩
  · rintro h ⟨p, hc, hp⟩
    exact h p hp hc
abbrev RegularValueCriterion := @p055_l14

/-- Values outside the range are regular. -/
theorem p055_l16 (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K) {f : M → N} {q : N}
    (h : q ∉ Set.range f) : q ∉ CriticalValues I J f := by
  rintro ⟨p, _, hp⟩
  exact h ⟨p, hp⟩
abbrev NonvalueRegular := @p055_l16

/-- Smooth map whose differential is one-to-one everywhere. -/
def p061_l03 (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K) (f : M → N) : Prop :=
  ContMDiff I J ∞ f ∧ ∀ p, Injective (mfderiv I J f p)
abbrev Immersion := @p061_l03

end Spivak.DifferentialGeometry1.Chapter02
