import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
namespace Lee.IntroductionToSmoothManifolds.Chapter13

open scoped RealInnerProductSpace

theorem p346_l49 {n : ℕ} (v w : EuclideanSpace ℝ (Fin n)) :
    ⟪v, w⟫_ℝ = ∑ i, v i * w i := by
  simp only [PiLp.inner_apply, Real.inner_apply]
abbrev EuclideanMetricComponents := @p346_l49

theorem p349_l07 {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (A : V →ₗ[ℝ] W) (g : W → W → ℝ) (hg : ∀ w, 0 < g w w ↔ w ≠ 0) :
    (∀ v, v ≠ 0 → 0 < g (A v) (A v)) ↔ Function.Injective A := by
  constructor
  · intro h x y hxy
    by_contra hne
    have hz : A (x - y) ≠ 0 := (hg _).mp (h _ (sub_ne_zero.mpr hne))
    exact hz (by rw [map_sub, hxy, sub_self])
  · intro h v hv
    exact (hg _).mpr fun he => hv (h (he.trans (map_zero A).symm))
abbrev PullbackPositivity := @p349_l07

end Lee.IntroductionToSmoothManifolds.Chapter13
