import Zorich.MathematicalAnalysis2.Chapter10.MeridianArea
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set

variable {a b : ℝ} {f v : ℝ → ℝ}

-- The constant derivative rule on a segment, including its ends.
private theorem meridianIncrement {c : ℝ}
    (rate : ∀ x ∈ Icc a b, HasDerivWithinAt f c (Icc a b) x)
    {x : ℝ} (member : x ∈ Icc a b) : f x - f a = c * (x - a) := by
  rcases member.1.eq_or_lt with equal | ordered
  · rw [equal, sub_self, sub_self, mul_zero]
  have continuous : ContinuousOn f (Icc a x) := by
    intro t inside
    have subset : Icc a x ⊆ Icc a b := Icc_subset_Icc_right member.2
    exact (rate t (subset inside)).continuousWithinAt.mono subset
  have interior (t : ℝ) (inside : t ∈ Ioo a x) : HasDerivAt f c t := by
    have upper := inside.2.trans_le member.2
    exact (rate t ⟨inside.1.le, upper.le⟩).hasDerivAt (Icc_mem_nhds inside.1 upper)
  obtain ⟨_, _, equation⟩ := exists_hasDerivAt_eq_slope f (fun _ => c) ordered continuous interior
  exact ((eq_div_iff (sub_pos.mpr ordered).ne').mp equation).symm

def meridianMomentum (f v : ℝ → ℝ) (t : ℝ) := f t * graphSpeedSlope (v t)

-- PDF 112:39–42. Write p = f v/√(1+v²), v = f′. Equation
-- (10.80) says p′ = √(1+v²), so (f² − p²)′ = 0. This gives
-- the first integral without assuming a second derivative of f.
theorem meridianFirstIntegral (ordered : a < b)
    (positive : ∀ t ∈ Icc a b, 0 < f t)
    (slope : ∀ t ∈ Icc a b, HasDerivWithinAt f (v t) (Icc a b) t)
    (equation : ∀ t ∈ Icc a b, HasDerivWithinAt (meridianMomentum f v)
      (graphSpeed (v t)) (Icc a b) t) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc a b, f t / graphSpeed (v t) = c := by
  let p := meridianMomentum f v
  have constant (t : ℝ) (member : t ∈ Icc a b) :
      HasDerivWithinAt (fun s => f s ^ 2 - p s ^ 2) 0 (Icc a b) t := by
    have cancel : p t * graphSpeed (v t) = f t * v t := by
      unfold p meridianMomentum graphSpeedSlope
      rw [mul_assoc, div_mul_cancel₀ _ (graphSpeed_positive _).ne']
    have rate : HasDerivWithinAt p (graphSpeed (v t)) (Icc a b) t := equation t member
    have derivative := ((slope t member).mul (slope t member)).sub (rate.mul rate)
    rw [mul_comm (v t), mul_comm (graphSpeed (v t)), cancel, sub_self] at derivative
    simp only [sq]
    exact derivative
  have identity (t : ℝ) : f t ^ 2 - p t ^ 2 = (f t / graphSpeed (v t)) ^ 2 := by
    have speed := (graphSpeed_positive (v t)).ne'
    have square : graphSpeed (v t) ^ 2 = 1 + v t ^ 2 := Real.sq_sqrt (by positivity)
    unfold p meridianMomentum graphSpeedSlope
    field_simp
    rw [square]
    ring
  have first := div_pos (positive a (left_mem_Icc.mpr ordered.le)) (graphSpeed_positive (v a))
  refine ⟨_, first, fun t member => ?_⟩
  have difference := meridianIncrement constant member
  rw [identity, identity, zero_mul] at difference
  exact (sq_eq_sq₀ (div_pos (positive t member) (graphSpeed_positive _)).le first.le).mp
    (sub_eq_zero.mp difference)

-- Substitute the first integral in p to get p = cv everywhere,
-- even at a horizontal tangent. Then (arsinh v)′ = 1/c.
theorem meridianCatenary {c : ℝ} (scale : 0 < c)
    (first : ∀ t ∈ Icc a b, f t / graphSpeed (v t) = c)
    (equation : ∀ t ∈ Icc a b, HasDerivWithinAt (meridianMomentum f v)
      (graphSpeed (v t)) (Icc a b) t) :
    ∃ center : ℝ, ∀ x ∈ Icc a b,
      f x = c * Real.cosh ((x - center) / c) ∧ v x = Real.sinh ((x - center) / c) := by
  have angle (x : ℝ) (member : x ∈ Icc a b) :
      HasDerivWithinAt (fun t => Real.arsinh (v t)) (1 / c) (Icc a b) x := by
    have velocity : HasDerivWithinAt v (graphSpeed (v x) / c) (Icc a b) x := by
      apply ((equation x member).div_const c).congr_of_mem _ member
      intro t inside
      change v t = meridianMomentum f v t / c
      rw [eq_div_iff scale.ne', meridianMomentum, graphSpeedSlope, ← first t inside]
      ring
    have cancel : (graphSpeed (v x))⁻¹ * (graphSpeed (v x) / c) = 1 / c := by
      rw [← mul_div_assoc, inv_mul_cancel₀ (graphSpeed_positive _).ne']
    rw [← cancel]
    exact velocity.arsinh
  refine ⟨a - c * Real.arsinh (v a), fun x member => ?_⟩
  have argument : (x - (a - c * Real.arsinh (v a))) / c = Real.arsinh (v x) := by
    have difference := meridianIncrement angle member
    rw [sub_eq_iff_eq_add.mp difference]
    field_simp
    ring
  rw [argument, Real.cosh_arsinh, Real.sinh_arsinh]
  exact ⟨(div_eq_iff (graphSpeed_positive _).ne').mp (first x member), rfl⟩

end
end Zorich.MathematicalAnalysis2.Chapter10
