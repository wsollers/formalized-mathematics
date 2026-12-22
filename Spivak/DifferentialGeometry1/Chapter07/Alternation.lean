import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

noncomputable section
namespace Spivak.DifferentialGeometry1.Chapter07
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ}

/-- Real alternating tensors of order k. -/
abbrev p216_l06 (k : ℕ) (V : Type*) [AddCommGroup V] [Module ℝ V] := V [⋀^Fin k]→ₗ[ℝ] ℝ
abbrev AlternatingTensor := @p216_l06

/-- Repeated vectors force vanishing. -/
theorem p216_l08 (T : AlternatingTensor k V) (v : Fin k → V) {i j : Fin k} (h : v i = v j) (hne : i ≠ j) :
    T v = 0 := T.map_eq_zero_of_eq v h hne
abbrev RepeatedArgument := @p216_l08

/-- Interchanging two distinct arguments reverses sign. -/
theorem p216_l09 (T : AlternatingTensor k V) (v : Fin k → V) {i j : Fin k} (h : i ≠ j) :
    T (v ∘ Equiv.swap i j) = -T v := T.map_swap v h
abbrev TranspositionSign := @p216_l09

/-- Arbitrary permutations contribute their sign. -/
theorem p216_l18 (T : AlternatingTensor k V) (v : Fin k → V) (σ : Equiv.Perm (Fin k)) :
    T (v ∘ σ) = Equiv.Perm.sign σ • T v := T.map_perm v σ
abbrev PermutationSign := @p216_l18

/-- Proposition 1(1) · Normalized alternation has alternating codomain. -/
def p217_l22 (T : MultilinearMap ℝ (fun _ : Fin k => V) ℝ) : AlternatingTensor k V :=
  (Nat.factorial k : ℝ)⁻¹ • MultilinearMap.alternatization T
abbrev Alternate := @p217_l22

/-- Proposition 1(2) · Normalized alternation fixes alternating forms. -/
theorem p218_l04 (T : AlternatingTensor k V) : Alternate T.toMultilinearMap = T := by
  have h : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  change (Nat.factorial k : ℝ)⁻¹ • MultilinearMap.alternatization
    (T : MultilinearMap ℝ (fun _ : Fin k => V) ℝ) = T
  rw [AlternatingMap.coe_alternatization, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ h]
abbrev AlternateFixed := @p218_l04

/-- Proposition 1(3) · Alternating twice is the same as alternating once. -/
theorem p218_l05 (T : MultilinearMap ℝ (fun _ : Fin k => V) ℝ) :
    Alternate (Alternate T).toMultilinearMap = Alternate T := AlternateFixed (Alternate T)
abbrev AlternateIdempotent := @p218_l05

/-- A degree-one generator squares to zero in the exterior algebra. -/
theorem p218_l19 (v : V) : ExteriorAlgebra.ι ℝ v * ExteriorAlgebra.ι ℝ v = 0 := ExteriorAlgebra.ι_sq_zero v
abbrev DegreeOneSquare := @p218_l19

/-- Problem 1 · The inverse on arguments makes this a left action. -/
theorem p242_l03 (σ τ : Equiv.Perm (Fin k)) (v : Fin k → V) :
    v ∘ (σ * τ)⁻¹ = (v ∘ τ⁻¹) ∘ σ⁻¹ := by rw [mul_inv_rev]; rfl
abbrev PermutationAction := @p242_l03

end Spivak.DifferentialGeometry1.Chapter07
