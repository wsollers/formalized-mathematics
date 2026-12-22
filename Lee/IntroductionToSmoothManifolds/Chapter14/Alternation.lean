import Mathlib.LinearAlgebra.Determinant
import Mathlib.Data.Real.Basic

noncomputable section
namespace Lee.IntroductionToSmoothManifolds.Chapter14

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {k n : ℕ}

abbrev p368_l14 (k : ℕ) (V : Type*) [AddCommGroup V] [Module ℝ V] :=
  AlternatingMap ℝ V ℝ (Fin k)
abbrev ExteriorForm := @p368_l14

theorem p368_l15 (ω : AlternatingMap ℝ V ℝ (Fin k)) (v : Fin k → V) {i j : Fin k} (h : i ≠ j) :
    ω (v ∘ Equiv.swap i j) = -ω v := ω.map_swap v h
abbrev ExchangeArguments := @p368_l15

theorem p368_l28 (ω : AlternatingMap ℝ V ℝ (Fin k)) (v : Fin k → V) {i j : Fin k}
    (hne : i ≠ j) (heq : v i = v j) : ω v = 0 := ω.map_eq_zero_of_eq v heq hne
abbrev RepeatedArgumentsVanish := @p368_l28

theorem proposition_14_9 (e : Module.Basis (Fin n) ℝ V) (ω : AlternatingMap ℝ V ℝ (Fin n))
    (T : V →ₗ[ℝ] V) (v : Fin n → V) : ω (T ∘ v) = LinearMap.det T * ω v := by
  rw [ω.eq_smul_basis_det e, AlternatingMap.smul_apply, AlternatingMap.smul_apply,
    e.det_comp, smul_eq_mul, smul_eq_mul, mul_left_comm]
abbrev TopFormTransformation := @proposition_14_9

end Lee.IntroductionToSmoothManifolds.Chapter14
