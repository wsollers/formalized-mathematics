import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

open Module Metric
local notation "E" n:max => EuclideanSpace ℝ (Fin n)
variable {n m k : ℕ}

local notation "R" => (E n →L[ℝ] E n)

theorem theorem_9_8 [NeZero n] (A : Rˣ) (B : R)
    (h : ‖B - (A : R)‖ * ‖(↑A⁻¹ : R)‖ < 1) : IsUnit B := by
  have p : 0 < ‖(↑A⁻¹ : R)‖ := norm_pos_iff.mpr (Units.ne_zero _)
  exact (A.ofNearby B (by rw [← one_div, lt_div_iff₀ p]; exact h)).isUnit
noncomputable abbrev NearbyInvertible := @theorem_9_8

theorem theorem_9_8_open (n : ℕ) :
    IsOpen {A : E n →L[ℝ] E n | IsUnit A} ∧
    ContinuousOn Ring.inverse {A : E n →L[ℝ] E n | IsUnit A} ∧
    ∀ A : E n →L[ℝ] E n, IsUnit A → IsUnit (Ring.inverse A) ∧
      Ring.inverse (Ring.inverse A) = A := by
  refine ⟨Units.isOpen, ?_, ?_⟩
  · rintro _ ⟨u, rfl⟩
    exact (NormedRing.inverse_continuousAt u).continuousWithinAt
  · rintro _ ⟨u, rfl⟩
    rw [Ring.inverse_unit, Ring.inverse_unit, inv_inv]
    exact ⟨(u⁻¹).isUnit, rfl⟩
noncomputable abbrev OpenInversion := @theorem_9_8_open

theorem theorem_9_8_lower [NeZero n] (A : Rˣ) (B : R) (x : E n) :
    (‖(↑A⁻¹ : R)‖⁻¹ - ‖B - (A : R)‖) * ‖x‖ ≤ ‖B x‖ := by
  have p := norm_pos_iff.mpr (Units.ne_zero A⁻¹)
  have l := (↑A⁻¹ : R).le_opNorm ((A : R) x)
  rw [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self] at l
  have q := (inv_mul_le_iff₀ p).mpr l
  have t := ((A : R) - B).le_opNorm x
  rw [sub_apply, norm_sub_rev (A : R) B] at t
  linarith [norm_sub_norm_le ((A : R) x) (B x)]
noncomputable abbrev PerturbationLowerBound := @theorem_9_8_lower

theorem theorem_9_8_bound [NeZero n] (A B : Rˣ)
    (h : ‖(B : R) - (A : R)‖ < ‖(↑A⁻¹ : R)‖⁻¹) :
    ‖(↑B⁻¹ : R)‖ ≤ (‖(↑A⁻¹ : R)‖⁻¹ - ‖(B : R) - (A : R)‖)⁻¹ := by
  have p := sub_pos.mpr h
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [le_inv_mul_iff₀ p]
  have q := theorem_9_8_lower A (B : R) ((↑B⁻¹ : R) x)
  rwa [← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self] at q
noncomputable abbrev NearbyInverseBound := @theorem_9_8_bound

theorem theorem_9_8_difference [NeZero n] (A B : Rˣ)
    (h : ‖(B : R) - (A : R)‖ < ‖(↑A⁻¹ : R)‖⁻¹) :
    (↑B⁻¹ : R) - (↑A⁻¹ : R) = (↑B⁻¹ : R) * ((A : R) - B) * (↑A⁻¹ : R) ∧
    ‖(↑B⁻¹ : R) - (↑A⁻¹ : R)‖ ≤
      (‖(↑A⁻¹ : R)‖⁻¹ - ‖(B : R) - (A : R)‖)⁻¹ * ‖(B : R) - (A : R)‖ * ‖(↑A⁻¹ : R)‖ := by
  have e : (↑B⁻¹ : R) - (↑A⁻¹ : R) = (↑B⁻¹ : R) * ((A : R) - B) * (↑A⁻¹ : R) := by
    rw [mul_sub, sub_mul, mul_assoc, Units.mul_inv, mul_one, Units.inv_mul, one_mul]
  refine ⟨e, ?_⟩
  rw [e]
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans ?_)
    (norm_nonneg _))
  rw [norm_sub_rev (A : R) B]
  exact mul_le_mul_of_nonneg_right (theorem_9_8_bound A B h) (norm_nonneg _)
noncomputable abbrev InverseDifference := @theorem_9_8_difference

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
