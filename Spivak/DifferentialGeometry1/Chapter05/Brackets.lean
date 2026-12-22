import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Tactic.Abel

noncomputable section
namespace Spivak.DifferentialGeometry1.Chapter05
open VectorField
open scoped Manifold ContDiff
variable {E F L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup L] [NormedSpace ℝ L]
  {H K P : Type*} [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace P]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K} {D : ModelWithCorners ℝ L P}
  {M N Z : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace Z]
  [ChartedSpace H M] [ChartedSpace K N] [ChartedSpace P Z]

/-- Commutator of additive operators on a function space. -/
def p168_l20 {A : Type*} [AddCommGroup A] (X Y : A →+ A) := X.comp Y - Y.comp X
abbrev OperatorBracket := @p168_l20

/-- The bracket is skew-symmetric. -/
theorem p170_l18 (X Y : ∀ p : M, TangentSpace I p) : mlieBracket I X Y = -mlieBracket I Y X :=
  mlieBracket_swap
abbrev BracketSkew := @p170_l18

/-- A field commutes with itself. -/
theorem p170_l18_self (X : ∀ p : M, TangentSpace I p) : mlieBracket I X X = 0 := mlieBracket_self
abbrev BracketSelf := @p170_l18_self

/-- Jacobi identity in the operator model. -/
theorem p170_l24 {A : Type*} [AddCommGroup A] (X Y Z : A →+ A) :
    OperatorBracket X (OperatorBracket Y Z) + OperatorBracket Y (OperatorBracket Z X) +
      OperatorBracket Z (OperatorBracket X Y) = 0 := by
  apply AddMonoidHom.ext
  intro x
  change (X (Y (Z x) - Z (Y x)) - (Y (Z (X x)) - Z (Y (X x)))) +
    (Y (Z (X x) - X (Z x)) - (Z (X (Y x)) - X (Z (Y x)))) +
    (Z (X (Y x) - Y (X x)) - (X (Y (Z x)) - Y (X (Z x)))) = 0
  rw [map_sub, map_sub, map_sub]
  abel
abbrev OperatorJacobi := @p170_l24

/-- The bracket vanishes where both fields vanish. -/
theorem p172_l02 {X Y : ∀ p : M, TangentSpace I p} {p : M} (hx : X p = 0) (hy : Y p = 0) :
    mlieBracket I X Y p = 0 := mlieBracketWithin_eq_zero_of_eq_zero (s := Set.univ) hx hy
abbrev BothVanish := @p172_l02

end Spivak.DifferentialGeometry1.Chapter05
