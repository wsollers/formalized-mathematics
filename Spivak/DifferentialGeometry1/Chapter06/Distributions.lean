import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

noncomputable section
namespace Spivak.DifferentialGeometry1.Chapter06
open scoped Manifold ContDiff
variable {E F L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup L] [NormedSpace ℝ L]
  {H K P : Type*} [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace P]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K} {D : ModelWithCorners ℝ L P}
  {M N Z : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace Z]
  [ChartedSpace H M] [ChartedSpace K N] [ChartedSpace P Z]

/-- An assignment of tangent subspaces, before imposing rank and local frame conditions. -/
abbrev p194_l14 (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :=
  ∀ p : M, Submodule ℝ (TangentSpace I p)
abbrev PlaneAssignment := @p194_l14

/-- The fibers all have the specified dimension, in finite-dimensional tangent spaces. -/
def p196_l09 (A : PlaneAssignment I M) (k : ℕ) : Prop := ∀ p, Module.finrank ℝ (A p) = k
abbrev HasPlaneRank := @p196_l09

/-- The differential of the given inclusion has image exactly the assigned plane. -/
def p196_l14 (J : ModelWithCorners ℝ F K) (A : PlaneAssignment I M) (i : N → M) : Prop :=
  ∀ p, LinearMap.range (mfderiv J I i p).toLinearMap = A (i p)
abbrev IntegralTangency := @p196_l14

/-- The tangency criterion characterizes which vectors lift through the differential. -/
theorem p196_l16 {A : PlaneAssignment I M} {i : N → M} (h : IntegralTangency J A i) (p : N)
    (v : TangentSpace I (i p)) : v ∈ A (i p) ↔ ∃ w, mfderiv J I i p w = v := by
  rw [← h p]
  rfl
abbrev IntegralVectorCriterion := @p196_l16

/-- A field takes its values in the assigned subspaces. -/
def p207_l02 (A : PlaneAssignment I M) (X : ∀ p : M, TangentSpace I p) : Prop := ∀ p, X p ∈ A p
abbrev LiesInPlanes := @p207_l02

/-- Linear combinations with function coefficients still take values in the distribution. -/
theorem p207_l04 {A : PlaneAssignment I M} {X Y : ∀ p : M, TangentSpace I p}
    (hx : LiesInPlanes A X) (hy : LiesInPlanes A Y) (a b : M → ℝ) :
    LiesInPlanes A (fun p => a p • X p + b p • Y p) :=
  fun p => (A p).add_mem ((A p).smul_mem _ (hx p)) ((A p).smul_mem _ (hy p))
abbrev CombinationStaysInPlanes := @p207_l04

end Spivak.DifferentialGeometry1.Chapter06
