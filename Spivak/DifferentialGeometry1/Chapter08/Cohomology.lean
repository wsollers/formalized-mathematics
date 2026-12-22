import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.Real.Basic

noncomputable section
namespace Spivak.DifferentialGeometry1.Chapter08
open scoped QuotientGroup
variable {A B C : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
  [AddCommGroup C] [Module ℝ C]

/-- Closed forms modulo the subspace of exact forms. -/
abbrev p278_l17 (exactForms : Submodule ℝ B) := B ⧸ exactForms
abbrev Cohomology := @p278_l17

/-- Closed representatives give the same class iff their difference is exact. -/
theorem p278_l27 (W : Submodule ℝ B) (x y : B) : (W.mkQ x : Cohomology W) = W.mkQ y ↔ x - y ∈ W :=
  Submodule.Quotient.eq W
abbrev EqualityOfClasses := @p278_l27

/-- For a differential complex, boundaries from the chosen support class are cycles. -/
theorem p283_l02 {d : A →ₗ[ℝ] B} {e : B →ₗ[ℝ] C} (h : e.comp d = 0) : LinearMap.range d ≤ LinearMap.ker e := by
  rintro _ ⟨x, rfl⟩
  exact LinearMap.congr_fun h x
abbrev BoundariesAreCycles := @p283_l02

/-- A linear pullback commuting with the differential sends closed representatives to closed representatives. -/
theorem p289_l17 {D : Type*} [AddCommGroup D] [Module ℝ D] (d : A →ₗ[ℝ] B) (e : C →ₗ[ℝ] D)
    (f : A →ₗ[ℝ] C) (g : B →ₗ[ℝ] D) (h : e.comp f = g.comp d) {x : A} (hx : d x = 0) :
    e (f x) = 0 := (LinearMap.congr_fun h x).trans (by change g (d x) = 0; rw [hx, map_zero])
abbrev PullbackPreservesCycles := @p289_l17

/-- The same commutation sends an exact representative to an exact one. -/
theorem p289_l19 {D : Type*} [AddCommGroup D] [Module ℝ D] (d : A →ₗ[ℝ] B) (e : C →ₗ[ℝ] D)
    (f : A →ₗ[ℝ] C) (g : B →ₗ[ℝ] D) (h : e.comp f = g.comp d) {y : B} (hy : y ∈ LinearMap.range d) :
    g y ∈ LinearMap.range e := by
  obtain ⟨x, rfl⟩ := hy
  exact ⟨f x, LinearMap.congr_fun h x⟩
abbrev PullbackPreservesBoundaries := @p289_l19

end Spivak.DifferentialGeometry1.Chapter08
