import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Ring

noncomputable section
open scoped InnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
namespace Gorodentsev.Algebra1.Chapter10

theorem p245_l07 (x y : V) : ⟪x, y⟫_ℝ = ⟪y, x⟫_ℝ := real_inner_comm y x
abbrev InnerSymmetry := @p245_l07

theorem p246_l29 (v : V) : ‖v‖ ^ 2 = ⟪v, v⟫_ℝ := (real_inner_self_eq_norm_sq v).symm
abbrev LengthSquared := @p246_l29

theorem p246_l34 (v : V) (a : ℝ) : (v ≠ 0 → 0 < ‖v‖) ∧ ‖a • v‖ = |a| * ‖v‖ :=
  ⟨norm_pos_iff.mpr, by rw [norm_smul, Real.norm_eq_abs]⟩
abbrev LengthScaling := @p246_l34

theorem p246_l35 (u v : V) : ⟪u, v⟫_ℝ = (‖u + v‖ ^ 2 - ‖u‖ ^ 2 - ‖v‖ ^ 2) / 2 ∧
    ⟪u, v⟫_ℝ = (‖u + v‖ ^ 2 - ‖u - v‖ ^ 2) / 4 := by
  rw [norm_add_sq_real, norm_sub_sq_real]
  constructor <;> ring
abbrev RecoverInnerProduct := @p246_l35

abbrev p246_l40 (u v : V) := ⟪u, v⟫_ℝ = 0
abbrev Perpendicular := @p246_l40

theorem p251_l06 (u v : V) : |⟪u, v⟫_ℝ| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
abbrev SchwarzBound := @p251_l06

theorem p253_l07 (U : Submodule ℝ V) [FiniteDimensional ℝ U] : IsCompl U Uᗮ := U.isCompl_orthogonal
abbrev OrthogonalComplement := @p253_l07

theorem p255_l14 (u v : V) : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
abbrev TriangleBound := @p255_l14

end Gorodentsev.Algebra1.Chapter10
