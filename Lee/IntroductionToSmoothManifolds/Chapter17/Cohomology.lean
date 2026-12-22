import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Data.Real.Basic

noncomputable section
namespace Lee.IntroductionToSmoothManifolds.Chapter17

variable {U V W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

abbrev p459_l15 (d : V →ₗ[ℝ] W) := LinearMap.ker d
abbrev ClosedForms := @p459_l15

abbrev p459_l23 (δ : U →ₗ[ℝ] V) := LinearMap.range δ
abbrev ExactForms := @p459_l23

theorem p459_l30 (δ : U →ₗ[ℝ] V) (d : V →ₗ[ℝ] W) (hd : d.comp δ = 0) :
    p459_l23 δ ≤ p459_l15 d := by
  rintro _ ⟨u, rfl⟩
  exact DFunLike.congr_fun hd u
abbrev ExactIsClosed := @p459_l30

def p459_l31 (δ : U →ₗ[ℝ] V) (d : V →ₗ[ℝ] W) :=
  (LinearMap.ker d) ⧸ (LinearMap.range δ).comap (LinearMap.ker d).subtype
abbrev CohomologyGroup := @p459_l31

theorem p459_l42 (δ : U →ₗ[ℝ] V) (d : V →ₗ[ℝ] W) :
    Subsingleton (p459_l31 δ d) ↔ ∀ v, d v = 0 → ∃ u, δ u = v := by
  let B := (LinearMap.range δ).comap (LinearMap.ker d).subtype
  change Subsingleton ((LinearMap.ker d) ⧸ B) ↔ _
  constructor
  · intro h v hv
    letI := h
    let z : LinearMap.ker d := ⟨v, hv⟩
    exact (Submodule.Quotient.mk_eq_zero B).mp (Subsingleton.elim (Submodule.Quotient.mk z) 0)
  · intro h
    have hz : ∀ q : (LinearMap.ker d) ⧸ B, q = 0 := by
      intro q
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective B q
      exact (Submodule.Quotient.mk_eq_zero B).mpr (h z z.property)
    exact ⟨fun a b => (hz a).trans (hz b).symm⟩
abbrev VanishingCohomology := @p459_l42

end Lee.IntroductionToSmoothManifolds.Chapter17
