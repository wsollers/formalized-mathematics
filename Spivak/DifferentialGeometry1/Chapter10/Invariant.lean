import Mathlib.Geometry.Manifold.Algebra.LeftInvariantDerivation
import Mathlib.Algebra.Lie.OfAssociative

noncomputable section
namespace Spivak.DifferentialGeometry1.Chapter10
open scoped Manifold ContDiff LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]

/-- Invariant fields in the smooth derivation model. -/
abbrev p389_l25 (I : ModelWithCorners ℝ E H) (G : Type*) [Group G] [TopologicalSpace G]
    [ChartedSpace H G] [LieGroup I ∞ G] := LeftInvariantDerivation I G
abbrev InvariantDerivation := @p389_l25

/-- The Lie bracket in the invariant derivation model acts by commutation. -/
theorem p391_l02 (X Y : InvariantDerivation I G) (f : C^∞⟮I, G; ℝ⟯) :
    ⁅X, Y⁆ f = X (Y f) - Y (X f) := rfl
abbrev InvariantCommutator := @p391_l02

/-- Alternation, skew symmetry and Jacobi in a Lie ring. -/
theorem p391_l15 {L : Type*} [LieRing L] (X Y Z : L) : ⁅X, X⁆ = 0 ∧ -⁅Y, X⁆ = ⁅X, Y⁆ ∧
    ⁅X, ⁅Y, Z⁆⁆ + ⁅Y, ⁅Z, X⁆⁆ + ⁅Z, ⁅X, Y⁆⁆ = 0 := ⟨lie_self X, lie_skew X Y, lie_jacobi X Y Z⟩
abbrev LieIdentities := @p391_l15

/-- The commutator of any associative ring satisfies Jacobi. -/
theorem p393_l02 {A : Type*} [Ring A] (x y z : A) :
    (x * (y * z - z * y) - (y * z - z * y) * x) + (y * (z * x - x * z) - (z * x - x * z) * y) +
    (z * (x * y - y * x) - (x * y - y * x) * z) = 0 := by
  letI : LieRing A := LieRing.ofAssociativeRing
  exact lie_jacobi x y z
abbrev AssociativeJacobi := @p393_l02

end Spivak.DifferentialGeometry1.Chapter10
