import Mathlib.Analysis.InnerProductSpace.Orientation

noncomputable section

namespace Lang.IntroductionToDifferentiableManifolds.Chapter10

open Module

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem p234_l07 (b c : OrthonormalBasis (Fin n) ℝ E) :
    b.toBasis.det c = 1 ∨ b.toBasis.det c = -1 := b.det_to_matrix_orthonormalBasis_real c
abbrev OrthonormalTransitionSign := @p234_l07

theorem p234_l10 (b c : OrthonormalBasis (Fin n) ℝ E) :
    b.toBasis.det = c.toBasis.det ↔ b.toBasis.orientation = c.toBasis.orientation :=
  OrthonormalBasis.same_orientation_iff_det_eq_det
abbrev SameOrientation := @p234_l10

theorem p234_l17 [Fact (finrank ℝ E = n)] (o : Orientation ℝ E (Fin n))
    (b : OrthonormalBasis (Fin n) ℝ E) (h : b.toBasis.orientation = o) :
    o.volumeForm b = 1 := by
  rw [o.volumeForm_robust b h]
  exact b.toBasis.det_self
abbrev NormalizedVolume := @p234_l17

theorem p234_l21_absolute [Fact (finrank ℝ E = n)] (o : Orientation ℝ E (Fin n))
    (b : OrthonormalBasis (Fin n) ℝ E) : |o.volumeForm b| = 1 :=
  o.abs_volumeForm_apply_of_orthonormal b
abbrev UnitAbsoluteVolume := @p234_l21_absolute

end Lang.IntroductionToDifferentiableManifolds.Chapter10
