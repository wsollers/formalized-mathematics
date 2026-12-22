import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Real.Basic

noncomputable section
namespace Lee.IntroductionToSmoothManifolds.Chapter18

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

abbrev p487_l32 (d₀ : B →+ C) := d₀.ker
abbrev Cycles := @p487_l32

abbrev p487_l33 (d₁ : A →+ B) := d₁.range
abbrev Boundaries := @p487_l33

theorem p487_l35 (d : B →+ C) (δ : A →+ B) (h : d.comp δ = 0) : p487_l33 δ ≤ p487_l32 d := by
  rintro _ ⟨a, rfl⟩
  exact DFunLike.congr_fun h a
abbrev BoundariesAreCycles := @p487_l35

abbrev p490_l24 (A : Type*) [AddCommGroup A] := A →+ ℝ
abbrev RealSingularCohomology := @p490_l24

abbrev p490_l32 (F : A →+ B) (γ : p490_l24 B) : p490_l24 A := γ.comp F
abbrev InducedPullback := @p490_l32

theorem p490_l38 (F : A →+ B) (G : B →+ C) (γ : p490_l24 C) :
    p490_l32 (G.comp F) γ = p490_l32 F (p490_l32 G γ) ∧
    p490_l32 (AddMonoidHom.id C) γ = γ := by
  constructor <;> apply AddMonoidHom.ext <;> intro x <;> rfl
abbrev PullbackFunctorLaws := @p490_l38

end Lee.IntroductionToSmoothManifolds.Chapter18
