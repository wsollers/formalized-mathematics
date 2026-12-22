import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Geometry.Manifold.DerivationBundle

noncomputable section
namespace Spivak.DifferentialGeometry1.Chapter04
open Module
variable {V W U : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup U] [Module ℝ U]

/-- Real covectors on a vector space. -/
abbrev p122_l07 (V : Type*) [AddCommGroup V] [Module ℝ V] := Dual ℝ V
abbrev RealDual := @p122_l07

/-- Pullback is precomposition. -/
theorem p122_l09 (f : V →ₗ[ℝ] W) (a : RealDual W) (v : V) : f.dualMap a v = a (f v) := rfl
abbrev DualEvaluation := @p122_l09

/-- Pulling back by the identity does nothing. -/
theorem p122_l12 (V : Type*) [AddCommGroup V] [Module ℝ V] :
    (LinearMap.id : V →ₗ[ℝ] V).dualMap = LinearMap.id := rfl
abbrev DualIdentity := @p122_l12

/-- Pullback reverses composition. -/
theorem p122_l13 (f : V →ₗ[ℝ] W) (g : U →ₗ[ℝ] V) :
    (f.comp g).dualMap = g.dualMap.comp f.dualMap := rfl
abbrev DualComposition := @p122_l13

/-- An isomorphism induces a dual isomorphism. -/
theorem p122_l14 (e : V ≃ₗ[ℝ] W) (a : RealDual W) (x : V) : e.dualMap a x = a (e x) := rfl
abbrev DualIsomorphism := @p122_l14

/-- Evaluation of the canonical bidual vector. -/
theorem p123_l02 (v : V) (a : RealDual V) : Dual.eval ℝ V v a = a v := rfl
abbrev BidualEvaluation := @p123_l02

open scoped Manifold ContDiff
variable {E F L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup L] [NormedSpace ℝ L]
  {H K P : Type*} [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace P]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K} {D : ModelWithCorners ℝ L P}
  {M N Z : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace Z]
  [ChartedSpace H M] [ChartedSpace K N] [ChartedSpace P Z]

/-- The cotangent fiber is the algebraic dual of the tangent fiber. -/
abbrev p124_l10 (I : ModelWithCorners ℝ E H) (p : M) := RealDual (TangentSpace I p)
abbrev CotangentFiber := @p124_l10

/-- The differential evaluated on a point derivation. -/
def p124_l18 (f : C^∞⟮I, M; ℝ⟯) {p : M} (v : PointDerivation I p) : ℝ := v f
abbrev DifferentialValue := @p124_l18

/-- Evaluation on a pushed vector is evaluation on the composite function. -/
theorem p124_l22 (c : C^∞⟮J, N; I, M⟯) (f : C^∞⟮I, M; ℝ⟯) {p : N} (v : PointDerivation J p) :
    DifferentialValue f (fdifferential c p v) = DifferentialValue (f.comp c) v := rfl
abbrev DifferentialAlongMap := @p124_l22

end Spivak.DifferentialGeometry1.Chapter04
