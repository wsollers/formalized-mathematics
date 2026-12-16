import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.Implicit
import Mathlib.Analysis.Calculus.LineDeriv.Basic

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

theorem implicit_plane (f : ℝ × ℝ → ℝ) {s : Set (ℝ × ℝ)} (hs : IsOpen s)
    (C : ContDiffOn ℝ 1 f s) {a b : ℝ} (h : (a,b) ∈ s) (z : f (a,b) = 0)
    (p : lineDeriv ℝ f (a,b) (1,0) ≠ 0) :
    ∃ (U : Set (ℝ × ℝ)) (W : Set ℝ) (g : ℝ → ℝ), IsOpen U ∧ (a,b) ∈ U ∧ U ⊆ s ∧
      IsOpen W ∧ b ∈ W ∧ ContDiffOn ℝ 1 g W ∧ g b = a ∧
      ∀ y ∈ W, ∀ x, ((x,y) ∈ U ∧ f (x,y) = 0) ↔ x = g y := by
  let D := fderiv ℝ f (a,b)
  have H : HasFDerivAt f D (a,b) :=
    ((C.contDiffAt (hs.mem_nhds h)).differentiableAt one_ne_zero).hasFDerivAt
  rw [(H.hasLineDerivAt _).lineDeriv] at p
  let A := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ p)
  let B := D.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)
  have e : D = (A : ℝ →L[ℝ] ℝ).coprod B := by
    apply ContinuousLinearMap.ext
    rintro ⟨u,v⟩
    change D (u,v) = u * D (1,0) + D (0,v)
    rw [← smul_eq_mul, ← map_smul, ← map_add]
    simp
  rw [e] at H
  obtain ⟨U,W,g,o,r,t,l,w,c,j,m,_⟩ := theorem_9_28 hs h C z H
  exact ⟨U,W,g,o,r,t,l,w,c,j,m⟩
noncomputable abbrev PlaneImplicitFunction := @implicit_plane

theorem implicit_plane_circle :
    ¬ ∃ g : ℝ → ℝ, ∀ᶠ x in 𝓝 (1:ℝ), x^2 + (g x)^2 - 1 = 0 := by
  rintro ⟨g,h⟩
  obtain ⟨x, hx, e⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 1, 1 < x from self_mem_nhdsWithin).and
    (h.filter_mono nhdsWithin_le_nhds)).exists
  change 1 < x at hx
  nlinarith [sq_nonneg (g x)]
noncomputable abbrev CircleImplicitObstruction := @implicit_plane_circle

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
