import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Topology.Algebra.Group.Basic

noncomputable section
namespace Spivak.DifferentialGeometry1.Chapter10
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {G : Type*} [Group G]

/-- Continuity of multiplication and inversion. -/
abbrev p386_l08 (G : Type*) [Group G] [TopologicalSpace G] := IsTopologicalGroup G
abbrev TopologicalGroup := @p386_l08

/-- A group with smooth operations relative to the given chart model. -/
abbrev p386_l14 (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace H G] := LieGroup I ∞ G
abbrev SmoothGroup := @p386_l14

/-- Smooth group operations imply smooth division. -/
theorem p386_l18 [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G] :
    ContMDiff (I.prod I) I ∞ (fun p : G × G => p.1 * p.2⁻¹) :=
  (contMDiff_fst : ContMDiff (I.prod I) I ∞ (@Prod.fst G G)).mul
    (contMDiff_snd : ContMDiff (I.prod I) I ∞ (@Prod.snd G G)).inv
abbrev DivisionSmooth := @p386_l18

/-- A real normed vector space is an additive Lie group. -/
theorem p386_l21 (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : LieAddGroup 𝓘(ℝ, V) ∞ V :=
  by infer_instance
abbrev VectorLieGroup := @p386_l21

/-- Proposition 1 · The component of the identity is a closed subgroup. -/
theorem p388_l19 (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    IsClosed (Subgroup.connectedComponentOfOne G : Set G) := isClosed_connectedComponent
abbrev IdentityComponentClosed := @p388_l19

/-- Left and right translations are smooth, also for the inverse multiplier. -/
theorem p389_l17 [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G] (a : G) :
    ContMDiff I I ∞ (fun x => a * x) ∧ ContMDiff I I ∞ (fun x => x * a) :=
  ⟨contMDiff_mul_left, contMDiff_mul_right⟩
abbrev TranslationsSmooth := @p389_l17

/-- Inversion interchanges right and left translation. -/
theorem p410_l07 (a b : G) : (b * a)⁻¹ = a⁻¹ * b⁻¹ := mul_inv_rev b a
abbrev InversionConjugatesTranslation := @p410_l07

/-- The translating element is determined by the value at the identity. -/
theorem p415_l02 {a b : G} (h : ∀ x, a * x = b * x) : a = b := by simpa using h 1
abbrev TranslationUnique := @p415_l02

/-- The point symmetry at a in group notation. -/
def p416_l09 (a b : G) := a * b⁻¹ * a
abbrev PointSymmetry := @p416_l09

/-- Point symmetry fixes the center and squares to the identity. -/
theorem p416_l09_inv (a : G) : PointSymmetry a a = a ∧ Function.Involutive (PointSymmetry a) := by
  constructor
  · simp [PointSymmetry, p416_l09]
  · intro b
    simp [PointSymmetry, p416_l09, mul_assoc]
abbrev SymmetryInvolutive := @p416_l09_inv

/-- Problem 1(a) · The inverse of the shear is obtained by left division. -/
def p421_l05 (G : Type*) [Group G] : (G × G) ≃ (G × G) where
  toFun p := (p.1, p.1 * p.2)
  invFun q := (q.1, q.1⁻¹ * q.2)
  left_inv p := by simp
  right_inv q := by simp
abbrev MultiplicationShear := @p421_l05

/-- Problem 2 · The closure of a subgroup is a subgroup. -/
theorem p421_l08 [TopologicalSpace G] [IsTopologicalGroup G] (S : Subgroup G) :
    ∃ T : Subgroup G, (T : Set G) = closure (S : Set G) := ⟨S.topologicalClosure, rfl⟩
abbrev SubgroupClosure := @p421_l08

end Spivak.DifferentialGeometry1.Chapter10
