import Zorich.MathematicalAnalysis2.Chapter10.CycloidTransitTime

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Real

-- PDF 111:28–30. A motion realizing the integral travel time.
-- Advance the cycloid parameter at the constant rate √(g/a).
-- The difference between acceleration and free fall is normal
-- to the velocity, including at intermediate cusps.
theorem cycloidMotion {g a : ℝ} (gravity : 0 < g) (scale : 0 < a) (T : ℝ) :
    ∃ X Y V W : ℝ → ℝ, FrictionlessMotion g (cycloidTransitTime g a T) X Y V W ∧
      X 0 = 0 ∧ Y 0 = 0 ∧ V 0 = 0 ∧ W 0 = 0 ∧
      (∀ τ : ℝ, (X τ, Y τ) = descentCycloid a (√(g / a) * τ)) ∧
      (X (cycloidTransitTime g a T), Y (cycloidTransitTime g a T)) = descentCycloid a T := by
  let rate := √(g / a)
  let X := fun τ => a * (1 - cos (rate * τ))
  let Y := fun τ => a * (rate * τ - sin (rate * τ))
  let V := fun τ => a * (sin (rate * τ) * rate)
  let W := fun τ => a * (rate - cos (rate * τ) * rate)
  have parameter (τ : ℝ) : HasDerivAt (fun s => rate * s) rate τ := by
    simpa using (hasDerivAt_id' τ).const_mul rate
  have balance : a * rate ^ 2 = g := by
    rw [show rate = √(g / a) from rfl, sq_sqrt (by positivity)]
    field_simp
  have finish : rate * cycloidTransitTime g a T = T := by
    rw [cycloidTransitTime_eq gravity scale, mul_left_comm, show rate = √(g / a) from rfl,
      ← Real.sqrt_mul (by positivity), show g / a * (a / g) = 1 by field_simp, sqrt_one, mul_one]
  refine ⟨X, Y, V, W, ?_, by simp [X], by simp [Y], by simp [V], by simp [W],
    fun _ => rfl, ?_⟩
  · refine ⟨by unfold X; fun_prop, by unfold Y; fun_prop, by unfold V; fun_prop,
      by unfold W; fun_prop, ?_, ?_⟩
    · intro τ _
      have depth := (((parameter τ).cos).const_sub 1).const_mul a
      rw [neg_mul, neg_neg] at depth
      exact ⟨depth, ((parameter τ).sub (parameter τ).sin).const_mul a⟩
    intro τ _
    refine ⟨g * cos (rate * τ) - g, g * sin (rate * τ), ?_, ?_, ?_⟩
    · have derivative := (((parameter τ).sin).mul_const rate).const_mul a
      rw [show a * (cos (rate * τ) * rate * rate) = g + (g * cos (rate * τ) - g) by
        linear_combination cos (rate * τ) * balance] at derivative
      exact derivative
    · have derivative := ((((parameter τ).cos).mul_const rate).const_sub rate).const_mul a
      rw [show a * -(-sin (rate * τ) * rate * rate) = g * sin (rate * τ) by
        linear_combination sin (rate * τ) * balance] at derivative
      exact derivative
    unfold V W
    ring
  unfold X Y descentCycloid
  rw [finish]

end
end Zorich.MathematicalAnalysis2.Chapter10
