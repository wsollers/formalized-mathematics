import Mathlib.Dynamics.Flow
import Mathlib.Topology.Instances.Real.Lemmas

noncomputable section
namespace Lee.IntroductionToSmoothManifolds.Chapter09

variable {M : Type*} [TopologicalSpace M]

abbrev p227_l27 (M : Type*) [TopologicalSpace M] := Flow ℝ M
abbrev GlobalFlow := @p227_l27

abbrev p227_l38 (θ : Flow ℝ M) (t : ℝ) := θ t
abbrev TimeMap := @p227_l38

theorem p227_l41 (θ : Flow ℝ M) (s t : ℝ) : θ t ∘ θ s = θ (t + s) ∧ θ 0 = id :=
  ⟨funext fun p => (θ.map_add t s p).symm, θ.map_zero⟩
abbrev TimeMapGroupLaws := @p227_l41

theorem p227_l45 (θ : Flow ℝ M) (t : ℝ) :
    ∃ e : M ≃ₜ M, (∀ x, e x = θ t x) ∧ (∀ x, e.symm x = θ (-t) x) :=
  ⟨θ.toHomeomorph t, fun _ => rfl, fun _ => rfl⟩
abbrev TimeMapHomeomorphism := @p227_l45

abbrev p227_l47 (θ : Flow ℝ M) (p : M) := fun t => θ t p
abbrev Trajectory := @p227_l47

theorem p228_l38 (θ : Flow ℝ M) (p : M) (s t : ℝ) :
    p227_l47 θ (θ s p) t = p227_l47 θ p (t + s) := (θ.map_add t s p).symm
abbrev ShiftTrajectory := @p228_l38

end Lee.IntroductionToSmoothManifolds.Chapter09
