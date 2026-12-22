import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.LinearAlgebra.Dual.Defs

noncomputable section
namespace Dieudonne.TreatiseOnAnalysis3.Chapter16
open scoped Manifold
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace H X] [ChartedSpace K Y]

/-- 16.20.1 · The cotangent fiber is dual to the tangent space. -/
abbrev p155_l14 (I : ModelWithCorners ℝ E H) (x : X) := Module.Dual ℝ (TangentSpace I x)
abbrev CotangentFiber := @p155_l14

/-- 16.20.8 · Fiber formula for a pullback, used at differentiability points. -/
def p159_l18 (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K) (f : X → Y)
    (ω : ∀ y : Y, CotangentFiber J y) (x : X) : CotangentFiber I x :=
  (ω (f x)).comp (mfderiv I J f x).toLinearMap
abbrev PullbackOneForm := @p159_l18

/-- 16.20.8 · The pullback of a differential is the differential of the composite. -/
theorem p159_l25 {f : X → Y} {g : Y → ℝ} (x : X) (hf : MDifferentiableAt I J f x)
    (hg : MDifferentiableAt J 𝓘(ℝ) g (f x)) :
    PullbackOneForm I J f (fun y => (mfderiv J 𝓘(ℝ) g y).toLinearMap) x =
      (mfderiv I 𝓘(ℝ) (g ∘ f) x).toLinearMap := by
  rw [mfderiv_comp x hg hf]
  rfl
abbrev PullbackOfDifferential := @p159_l25

/-- 16.21.2 · A continuous nonvanishing coefficient on a connected base has constant sign. -/
theorem p170_l05 [PreconnectedSpace X] {f : X → ℝ} (hf : Continuous f) (hne : ∀ x, f x ≠ 0) :
    (∀ x, 0 < f x) ∨ (∀ x, f x < 0) := by
  classical
  by_cases h : ∀ x, 0 < f x
  · exact Or.inl h
  right
  obtain ⟨a, ha⟩ := not_forall.mp h
  intro b
  apply lt_of_not_ge
  intro hb
  obtain ⟨c, hc⟩ := intermediate_value_univ a b hf (show 0 ∈ Set.Icc (f a) (f b) from ⟨le_of_not_gt ha, hb⟩)
  exact hne c hc
abbrev OrientationSign := @p170_l05

end Dieudonne.TreatiseOnAnalysis3.Chapter16
