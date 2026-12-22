import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
namespace Spivak.DifferentialGeometry1.Chapter02
open scoped Manifold ContDiff
variable {E F L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup L] [NormedSpace ℝ L]
  {H K P : Type*} [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace P]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K} {D : ModelWithCorners ℝ L P}
  {M N Z : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace Z]
  [ChartedSpace H M] [ChartedSpace K N] [ChartedSpace P Z]

/-- A homeomorphism between open subsets, with n coordinates. -/
abbrev p043_l16 (n : ℕ) (M : Type*) [TopologicalSpace M] := OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))
abbrev Chart := @p043_l16

/-- Read a specified chart coordinate on its domain. -/
def p043_l21 {n : ℕ} (c : Chart n M) (i : Fin n) (p : c.source) := c p i
abbrev Coordinate := @p043_l21

/-- The inverse is smooth and undoes the original map. -/
theorem p045_l02 (e : M ≃ₘ⟮I, J⟯ N) : ContMDiff J I ∞ e.symm ∧ ∀ x, e.symm (e x) = x :=
  ⟨e.symm.contMDiff, e.symm_apply_apply⟩
abbrev InverseDiffeomorphism := @p045_l02

/-- A map smooth in local coordinates. -/
abbrev p046_l02 (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K) (f : M → N) := ContMDiff I J ∞ f
abbrev SmoothMap := @p046_l02

/-- Both product projections are smooth. -/
theorem p047_l02 (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)
    (M N : Type*) [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace K N] :
    ContMDiff (I.prod J) I ∞ (@Prod.fst M N) ∧ ContMDiff (I.prod J) J ∞ (@Prod.snd M N) :=
  ⟨contMDiff_fst, contMDiff_snd⟩
abbrev ProjectionSmooth := @p047_l02

/-- Problem 3(a) · Smooth maps are continuous and closed under composition. -/
theorem p068_l26 {f : M → N} {g : N → Z} (hf : SmoothMap I J f) (hg : SmoothMap J D g) :
    Continuous f ∧ SmoothMap I D (g ∘ f) := ⟨hf.continuous, hg.comp hf⟩
abbrev SmoothContinuityComposition := @p068_l26

end Spivak.DifferentialGeometry1.Chapter02
