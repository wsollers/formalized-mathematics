import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

noncomputable section

namespace Lang.IntroductionToDifferentiableManifolds.Chapter04

open Set Manifold
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
  [BoundarylessManifold I X] {v : (x : X) → TangentSpace I x} {γ δ : ℝ → X}

abbrev p091_l28 (γ : ℝ → X) (v : (x : X) → TangentSpace I x) (J : Set ℝ) :=
  IsMIntegralCurveOn γ v J
abbrev IntegralCurveOn := @p091_l28

theorem p091_l38 [CompleteSpace E] {x₀ : X}
    (hv : CMDiffAt 1 (fun x => (⟨x, v x⟩ : TangentBundle I X)) x₀) :
    ∃ γ : ℝ → X, γ 0 = x₀ ∧ IsMIntegralCurveAt γ v 0 :=
  exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless 0 hv
abbrev LocalIntegralCurve := @p091_l38

theorem theorem_2_1_bounded [T2Space X] {a b c d : ℝ}
    (hv : CMDiff 1 (fun x => (⟨x, v x⟩ : TangentBundle I X)))
    (hγ : IsMIntegralCurveOn γ v (Ioo a b)) (hδ : IsMIntegralCurveOn δ v (Ioo c d))
    (h₀ : (0 : ℝ) ∈ Ioo a b ∩ Ioo c d) (h : γ 0 = δ 0) :
    EqOn γ δ (Ioo a b ∩ Ioo c d) := by
  have hi : Ioo a b ∩ Ioo c d = Ioo (max a c) (min b d) := by
    ext t
    simp only [mem_inter_iff, mem_Ioo, max_lt_iff, lt_min_iff, and_assoc, and_left_comm, and_comm]
  have h₁ := hγ.mono (inter_subset_left (s := Ioo a b) (t := Ioo c d))
  have h₂ := hδ.mono (inter_subset_right (s := Ioo a b) (t := Ioo c d))
  rw [hi] at h₀ h₁ h₂ ⊢
  exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless h₀ hv h₁ h₂ h
abbrev AgreementOnOverlap := @theorem_2_1_bounded

theorem p092_l04_local {t : ℝ} (hv : CMDiffAt 1 (fun x => (⟨x, v x⟩ : TangentBundle I X)) (γ t))
    (hγ : IsMIntegralCurveAt γ v t) (hδ : IsMIntegralCurveAt δ v t) (h : γ t = δ t) :
    γ =ᶠ[𝓝 t] δ := isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless hv hγ hδ h
abbrev LocalUniqueness := @p092_l04_local

theorem theorem_2_1_global [T2Space X] (hv : CMDiff 1 (fun x => (⟨x, v x⟩ : TangentBundle I X)))
    (hγ : IsMIntegralCurve γ v) (hδ : IsMIntegralCurve δ v) (h : γ 0 = δ 0) : γ = δ :=
  isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless hv hγ hδ h
abbrev GlobalUniqueness := @theorem_2_1_global

end Lang.IntroductionToDifferentiableManifolds.Chapter04
