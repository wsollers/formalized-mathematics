import Mathlib.Algebra.Exact.Sequence
import Mathlib.Data.Real.Basic

noncomputable section
namespace Spivak.DifferentialGeometry1.Chapter11
open Function
variable {A B C : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
  [AddCommGroup C] [Module ℝ C]

/-- The difference of agreeing restrictions of a global form is zero. -/
theorem p434_l23 {D : Type*} [AddCommGroup D] [Module ℝ D] (i : A →ₗ[ℝ] B) (j : A →ₗ[ℝ] C)
    (u : B →ₗ[ℝ] D) (v : C →ₗ[ℝ] D) (h : u.comp i = v.comp j) (x : A) :
    u (i x) - v (j x) = 0 := sub_eq_zero.mpr (LinearMap.congr_fun h x)
abbrev OverlapCancellation := @p434_l23

/-- Exactness after a zero map is injectivity. -/
theorem p435_l08 (f : A →ₗ[ℝ] B) : Exact (0 : ℝ →ₗ[ℝ] A) f ↔ Injective f :=
  LinearMap.exact_zero_iff_injective ℝ f
abbrev LeftEndpoint := @p435_l08

/-- Exactness before a zero map is surjectivity. -/
theorem p435_l09 (f : A →ₗ[ℝ] B) : Exact f (0 : B →ₗ[ℝ] ℝ) ↔ Surjective f :=
  LinearMap.exact_zero_iff_surjective ℝ f
abbrev RightEndpoint := @p435_l09

/-- The cochain condition in two consecutive degrees. -/
def p436_l04 (d : A →ₗ[ℝ] B) (e : B →ₗ[ℝ] C) : Prop := e.comp d = 0
abbrev ComplexCondition := @p436_l04

/-- A morphism of cochain complexes commutes with the differential in each degree. -/
def p436_l07 {D : Type*} [AddCommGroup D] [Module ℝ D] (d : A →ₗ[ℝ] B) (e : C →ₗ[ℝ] D)
    (f : A →ₗ[ℝ] C) (g : B →ₗ[ℝ] D) : Prop := g.comp d = e.comp f
abbrev CochainSquare := @p436_l07

/-- Exactness means that the range of one map equals the kernel of the next. -/
theorem p437_l09 (f : A →ₗ[ℝ] B) (g : B →ₗ[ℝ] C) : Exact f g ↔ LinearMap.ker g = LinearMap.range f :=
  LinearMap.exact_iff
abbrev ExactnessCriterion := @p437_l09

/-- Exact sequences have zero consecutive composites. -/
theorem p437_l13 {f : A →ₗ[ℝ] B} {g : B →ₗ[ℝ] C} (h : Exact f g) : ComplexCondition f g :=
  h.linearMap_comp_eq_zero
abbrev ExactImpliesComplex := @p437_l13

/-- Proposition 4 · The alternating dimension sum of a finite exact sequence with at least two terms vanishes. -/
theorem p440_l14 {n : ℕ} (V : Fin (n + 2) → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
    [∀ i, FiniteDimensional ℝ (V i)] (f : (i : Fin (n + 1)) → V i.castSucc →ₗ[ℝ] V i.succ)
    (hi : Injective (f 0)) (he : ∀ i : Fin n, Exact (f i.castSucc) (f i.succ))
    (hs : Surjective (f (Fin.last n))) : ∑ i, (-1) ^ i.val * (Module.finrank ℝ (V i) : ℤ) = 0 :=
  Module.sum_neg_one_pow_finrank_eq_zero_of_exact V f hi he hs
abbrev EulerExactSequence := @p440_l14

end Spivak.DifferentialGeometry1.Chapter11
