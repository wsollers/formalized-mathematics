import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.DerivationBundle
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

noncomputable section
namespace Spivak.DifferentialGeometry1.Chapter03
open scoped Manifold ContDiff
variable {E F L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup L] [NormedSpace ℝ L]
  {H K P : Type*} [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace P]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K} {D : ModelWithCorners ℝ L P}
  {M N Z : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace Z]
  [ChartedSpace H M] [ChartedSpace K N] [ChartedSpace P Z]

/-- A model tangent vector is transported with its base point. -/
def p080_l09 (f : E → F) (v : E × E) := (f v.1, fderiv ℝ f v.1 v.2)
abbrev ModelTangentMap := @p080_l09

/-- The map on any fixed fiber is linear: addition law. -/
theorem p080_l16 (f : E → F) (p v w : E) : (ModelTangentMap f (p, v + w)).2 =
    (ModelTangentMap f (p, v)).2 + (ModelTangentMap f (p, w)).2 :=
  map_add (fderiv ℝ f p) v w
abbrev TangentMapAddition := @p080_l16

/-- The embedded plane as the range in the ambient vector space of a parametrization derivative. -/
def p083_l09 (u : E → F) (x : E) := LinearMap.range (fderiv ℝ u x).toLinearMap
abbrev EmbeddedPlane := @p083_l09

/-- The total space with its point-indexed fibers. -/
abbrev p090_l08 (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] := TangentBundle I M
abbrev TangentTotalSpace := @p090_l08

/-- Theorem 1(1) · Identity law. -/
theorem p090_l11 (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :
    tangentMap I I (@id M) = id := tangentMap_id
abbrev TangentIdentity := @p090_l11

/-- Theorem 1(1) · Composition law. -/
theorem p090_l12 {f : M → N} {g : N → Z} (hf : MDifferentiable I J f) (hg : MDifferentiable J D g) :
    tangentMap I D (g ∘ f) = tangentMap J D g ∘ tangentMap I J f := tangentMap_comp hg hf
abbrev TangentComposition := @p090_l12

/-- The tangent map lies over the original map. -/
theorem p092_l15 (J : ModelWithCorners ℝ F K) (f : M → N) (p : TangentTotalSpace I M) :
    (tangentMap I J f p).1 = f p.1 := rfl
abbrev TangentProjection := @p092_l15

/-- A derivation based at p on the algebra of smooth functions. -/
abbrev p093_l07 (I : ModelWithCorners ℝ E H) (p : M) := PointDerivation I p
abbrev DerivationAt := @p093_l07

/-- Push a point derivation forward by precomposing the test function. -/
theorem p095_l02 (f : C^∞⟮I, M; J, N⟯) {p : M} (v : DerivationAt I p) (g : C^∞⟮J, N; ℝ⟯) :
    fdifferential f p v g = v (g.comp f) := fdifferential_apply f v g
abbrev DerivationPushforward := @p095_l02

/-- Composition in the point derivation model. -/
theorem p095_l02_comp (g : C^∞⟮J, N; D, Z⟯) (f : C^∞⟮I, M; J, N⟯) (p : M) :
    fdifferential (g.comp f) p = (fdifferential g (f p)).comp (fdifferential f p) :=
  fdifferential_comp g f p
abbrev DerivationComposition := @p095_l02_comp

/-- Addition of tangent assignments is fiberwise. -/
theorem p097_l27 (X Y : ∀ p : M, TangentSpace I p) (p : M) : (X + Y) p = X p + Y p := rfl
abbrev VectorFieldSum := @p097_l27

/-- Scaling a vector field by a scalar function is pointwise. -/
theorem p097_l29 (f : M → ℝ) (X : ∀ p : M, TangentSpace I p) (p : M) : (f • X) p = f p • X p := rfl
abbrev VectorFieldScaling := @p097_l29

end Spivak.DifferentialGeometry1.Chapter03
