import Zorich.MathematicalAnalysis2.Chapter10.BrachistochroneSupport

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Real

variable {α β θ X Y Z : ℝ}

-- PDF 113:25. Split the angle θ between the two legs.
-- The cotangent at each smaller angle exceeds that at θ,
-- and the two cotangents have positive sum even for obtuse θ.
theorem splitCotangents (first : 0 < α) (second : 0 < β)
    (total : α + β = θ) (early : θ < π) :
    phaseCotangent θ < phaseCotangent α ∧ phaseCotangent θ < phaseCotangent β ∧
      0 < phaseCotangent α + phaseCotangent β := by
  have sa := sin_pos_of_pos_of_lt_pi first (by linarith)
  have sb := sin_pos_of_pos_of_lt_pi second (by linarith)
  have st := sin_pos_of_pos_of_lt_pi (by linarith : 0 < θ) early
  unfold phaseCotangent
  refine ⟨(div_lt_div_iff₀ st sa).mpr ?_, (div_lt_div_iff₀ st sb).mpr ?_, ?_⟩
  · have difference := sin_sub θ α
    rw [show θ - α = β by linarith] at difference
    nlinarith
  · have difference := sin_sub θ β
    rw [show θ - β = α by linarith] at difference
    nlinarith
  rw [div_add_div _ _ sa.ne' sb.ne']
  apply div_pos _ (mul_pos sa sb)
  have sum := sin_add α β
  rw [total] at sum
  nlinarith

-- The three height differences satisfy all three triangle
-- inequalities. Decompose them into their three nonnegative
-- half-differences so that no sign assumption on cot θ is needed.
theorem heightSupportTriangle (first : 0 < α) (second : 0 < β)
    (total : α + β = θ) (early : θ < π)
    (direct : Z ≤ X + Y) (left : X ≤ Y + Z) (right : Y ≤ X + Z) :
    Z * phaseCotangent θ ≤ X * phaseCotangent α + Y * phaseCotangent β := by
  obtain ⟨small, other, sum⟩ := splitCotangents first second total early
  have one := mul_nonneg (sub_nonneg.mpr right) (sub_nonneg.mpr small.le)
  have two := mul_nonneg (sub_nonneg.mpr left) (sub_nonneg.mpr other.le)
  have three := mul_nonneg (sub_nonneg.mpr direct) sum.le
  linarith

end
end Zorich.MathematicalAnalysis2.Chapter10
