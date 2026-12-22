import Mathlib.Geometry.Manifold.Riemannian.PathELength

noncomputable section
namespace Spivak.DifferentialGeometry1.Chapter09
open Manifold Set
open scoped Manifold ENNReal ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Integral of speed as an extended nonnegative number. -/
abbrev p327_l26 (I : ModelWithCorners ℝ E H) [∀ x : M, ENorm (TangentSpace I x)] (γ : ℝ → M)
    (a b : ℝ) := pathELength I γ a b
abbrev ExtendedLength := @p327_l26

/-- Length is additive when an interval is cut in two. -/
theorem p328_l02 (I : ModelWithCorners ℝ E H) [∀ x : M, ENorm (TangentSpace I x)] (γ : ℝ → M)
    {a b c : ℝ} (h : a ≤ b) (g : b ≤ c) :
    ExtendedLength I γ a b + ExtendedLength I γ b c = ExtendedLength I γ a c := pathELength_add h g
abbrev LengthSubdivision := @p328_l02

/-- Distance is bounded by the length of each C¹ competitor. -/
theorem p329_l27 (I : ModelWithCorners ℝ E H) [∀ x : M, ENorm (TangentSpace I x)]
    [∀ x : M, ENormSMulClass ℝ (TangentSpace I x)] {γ : ℝ → M} {a b : ℝ}
    (h : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b)) (hab : a ≤ b) :
    riemannianEDist I (γ a) (γ b) ≤ ExtendedLength I γ a b :=
  riemannianEDist_le_pathELength h rfl rfl hab
abbrev DistanceBound := @p329_l27

/-- Reflexivity, symmetry and the triangle inequality for extended distance. -/
theorem p329_l29 (I : ModelWithCorners ℝ E H) [∀ x : M, ENorm (TangentSpace I x)]
    [∀ x : M, ENormSMulClass ℝ (TangentSpace I x)] (x y z : M) :
    riemannianEDist I x x = 0 ∧ riemannianEDist I x y = riemannianEDist I y x ∧
      riemannianEDist I x z ≤ riemannianEDist I x y + riemannianEDist I y z :=
  ⟨riemannianEDist_self, riemannianEDist_comm, riemannianEDist_triangle⟩
abbrev DistanceLaws := @p329_l29

end Spivak.DifferentialGeometry1.Chapter09
