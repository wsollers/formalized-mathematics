import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
open scoped InnerProductSpace
variable {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
namespace Gorodentsev.Algebra1.Chapter19

abbrev p494_l05 (u w : W) := ⟪w, u⟫_ℂ
abbrev BookPairing := @p494_l05

theorem p496_l09 (u w : W) : ‖BookPairing u w‖ ≤ ‖u‖ * ‖w‖ :=
  (norm_inner_le_norm w u).trans_eq (mul_comm _ _)
abbrev HermitianSchwarz := @p496_l09

theorem corollary_19_1 (u w : W) : ‖u + w‖ ≤ ‖u‖ + ‖w‖ := norm_add_le u w
abbrev HermitianTriangle := @corollary_19_1

theorem p500_l32 [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] (F : U →ₗ[ℂ] W) (u : U) (w : W) :
    BookPairing (F u) w = BookPairing u (F.adjoint w) := (F.adjoint_inner_left u w).symm
abbrev AdjointPairing := @p500_l32

theorem p501_l12 [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] (F : U →ₗ[ℂ] W) :
    F.adjoint.adjoint = F := F.adjoint_adjoint
abbrev AdjointInvolution := @p501_l12

theorem p501_l16 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (F : V →ₗ[ℂ] W) (G : U →ₗ[ℂ] V) : (F.comp G).adjoint = G.adjoint.comp F.adjoint :=
  LinearMap.adjoint_comp F G
abbrev AdjointsReverseComposition := @p501_l16

theorem exercise_19_13 [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] (F : U →ₗ[ℂ] W) :
    LinearMap.ker F.adjoint = (LinearMap.range F)ᗮ := F.orthogonal_range.symm
abbrev AdjointKernel := @exercise_19_13

end Gorodentsev.Algebra1.Chapter19
