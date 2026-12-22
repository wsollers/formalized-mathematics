import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Tactic.Ring

noncomputable section
namespace Spivak.DifferentialGeometry1.Chapter09
open scoped RealInnerProductSpace
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The value of the metric on a repeated vector is its squared norm. -/
theorem p318_l02 (x : V) : ⟪x, x⟫_ℝ = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
abbrev NormSquare := @p318_l02

/-- Theorem 1(1) · Absolute homogeneity. -/
theorem p318_l10 (a : ℝ) (v : V) : ‖a • v‖ = |a| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
abbrev NormScaling := @p318_l10

/-- Theorem 1(2) · Schwarz inequality. -/
theorem p318_l11 (x y : V) : |⟪x, y⟫_ℝ| ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm x y
abbrev Schwarz := @p318_l11

/-- Theorem 1(3) · Triangle inequality. -/
theorem p318_l13 (x y : V) : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
abbrev Triangle := @p318_l13

/-- Theorem 2 · Both polarization identities. -/
theorem p319_l07 (x y : V) : ⟪x, y⟫_ℝ = (‖x + y‖ ^ 2 - ‖x‖ ^ 2 - ‖y‖ ^ 2) / 2 ∧
    ⟪x, y⟫_ℝ = (‖x + y‖ ^ 2 - ‖x - y‖ ^ 2) / 4 := by
  rw [norm_add_sq_real, norm_sub_sq_real]
  constructor <;> ring
abbrev Polarization := @p319_l07

/-- A linear map preserving lengths preserves the inner product. -/
theorem p319_l13 (f : V →ₗ[ℝ] W) (h : ∀ v, ‖f v‖ = ‖v‖) (v w : V) : ⟪f v, f w⟫_ℝ = ⟪v, w⟫_ℝ := by
  rw [(Polarization (f v) (f w)).1, ← map_add, h, h, h]
  exact (Polarization v w).1.symm
abbrev LinearNormPreserver := @p319_l13

/-- Theorem 3 · Existence of an orthonormal basis indexed by dimension. -/
theorem p319_l18 (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    Nonempty (OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V) := ⟨stdOrthonormalBasis ℝ V⟩
abbrev OrthonormalBasisExists := @p319_l18

/-- A pulled-back metric is definite exactly for injective linear maps. -/
theorem p326_l09 (f : V →ₗ[ℝ] W) : (∀ v, ⟪f v, f v⟫_ℝ = 0 → v = 0) ↔ Function.Injective f := by
  constructor
  · intro h x y he
    apply sub_eq_zero.mp
    apply h
    rw [map_sub, he, sub_self, inner_zero_left]
  · intro h x hx
    apply h
    rw [map_zero]
    simpa [real_inner_self_eq_norm_sq] using hx
abbrev PullbackDefiniteness := @p326_l09

/-- The normal plane is the orthogonal complement of the tangent image. -/
def p359_l04 (T : Submodule ℝ V) := Tᗮ
abbrev NormalSpace := @p359_l04

/-- Membership in the normal plane tests every tangent vector. -/
theorem p359_l07 (T : Submodule ℝ V) (v : V) : v ∈ NormalSpace T ↔ ∀ w ∈ T, ⟪v, w⟫_ℝ = 0 :=
  T.mem_orthogonal' v
abbrev NormalCriterion := @p359_l07

end Spivak.DifferentialGeometry1.Chapter09
