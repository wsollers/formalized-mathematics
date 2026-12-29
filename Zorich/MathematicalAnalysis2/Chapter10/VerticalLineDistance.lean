import Zorich.MathematicalAnalysis2.Chapter10.FirstArchDistance

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Real

variable {g X B : ℝ}

-- PDF 113:17–22. At the deepest point θ = π/2 the coefficient
-- of depth in the comparison vanishes. Thus the bound applies
-- to the whole vertical line y = πr at once.
theorem verticalLineTimeBound (gravity : 0 < g) (depth : 0 ≤ X) (across : 0 < B) :
    π * √(B / π / g) ≤ brachistochroneDistance g X B := by
  have radius : 0 < B / π := by positivity
  suffices bound : π * √(B / π / g) ∈ lowerBounds (spatialTravelTimes g X B) from
    bound (distanceAttained gravity depth across)
  apply lowerBoundByProjection
  rintro a b p ordered ⟨path, origin, finish⟩
  have phase : π / 2 ≤ descentPhase g (B / π) a p b := by
    apply supportTimeBound gravity radius ordered path origin
      ⟨by positivity, by linarith [pi_pos]⟩
    rw [finish, cycloidDifference, phaseCotangent, cos_pi_div_two, zero_div, mul_zero, sub_zero]
    change 2 * (B / π) * (π / 2) - B ≤ 0
    rw [show 2 * (B / π) * (π / 2) = B by field_simp]
    exact sub_nonpos.mpr le_rfl
  rw [descentPhase, le_div_iff₀ (by positivity : 0 < 2 * √(B / π / g))] at phase
  linarith

-- Supplied solution of §10.6.4 Problem 6(a). The height on
-- the fixed line is signed relative to P₀. Interchange the
-- endpoints for a point above P₀. A line through P₀ has
-- distance zero, attained at P₀ itself.
theorem exercise_10_6_6_a (gravity : 0 < g) (separation : 0 ≤ B) :
    let times := range (fun x : ℝ => brachistochroneDistance g |x| B)
    brachistochroneDistance g (2 * (B / π)) B = √(π * B / g) ∧
    IsLeast times (√(π * B / g)) := by
  intro times
  rcases separation.eq_or_lt with same | across
  · subst B
    have zero := coincidentDescent g
    simp only [mul_zero, zero_div, sqrt_zero]
    refine ⟨zero, ⟨0, by simp [zero]⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    change 0 ≤ brachistochroneDistance g |x| 0
    rcases (abs_nonneg x).eq_or_lt with origin | positive
    · rw [← origin, zero]
    exact le_csInf (verticalTravelTimesNonempty gravity positive)
      (fun _ ht => spatialTravelTimesNonnegative g |x| 0 ht)
  have radius : 0 < B / π := by positivity
  have finish : descentCycloid (B / π) π = (2 * (B / π),B) := by
    rw [descentCycloid, cos_pi, sin_pi, sub_zero, div_mul_cancel₀ _ pi_pos.ne']
    congr 1
    ring
  have equal : π * √(B / π / g) = √(π * B / g) := by
    calc
      _ = √(π ^ 2) * √(B / π / g) := by rw [sqrt_sq pi_pos.le]
      _ = √(π * B / g) := by
        rw [← sqrt_mul (sq_nonneg π)]
        congr 1
        field_simp
  have attained := (firstArchDistance gravity radius
    ⟨pi_pos, by linarith [pi_pos]⟩ finish).trans equal
  refine ⟨attained, ⟨2 * (B / π), ?_⟩, ?_⟩
  · dsimp only
    rw [abs_of_pos (by positivity : 0 < 2 * (B / π))]
    exact attained
  rintro _ ⟨x, rfl⟩
  exact equal.symm.trans_le (verticalLineTimeBound gravity (abs_nonneg x) across)

abbrev BrachistochroneDistanceToVerticalLine := @exercise_10_6_6_a

end
end Zorich.MathematicalAnalysis2.Chapter10
