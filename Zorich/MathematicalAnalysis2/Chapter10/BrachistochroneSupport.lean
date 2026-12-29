import Zorich.MathematicalAnalysis2.Chapter10.BrachistochroneAsymptotics

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Real Filter Topology

variable {g X B θ : ℝ}

-- PDF 113:25. The infimum used for the distance in part (a)
-- is a minimum also on the vertical and for coincident points.
theorem brachistochroneTimeAttained (gravity : 0 < g) (depth : 0 ≤ X) (horizontal : 0 ≤ B) :
    brachistochroneDistance g X B ∈ spatialTravelTimes g X B := by
  rcases horizontal.eq_or_lt with equal | across
  · subst B
    rcases depth.eq_or_lt with equal | down
    · subst X
      rw [coincidentDescent]
      exact coincidentTimeAvailable g
    rw [freeFallDistance gravity down]
    exact freeFallTimeAvailable gravity down
  exact distanceAttained gravity depth across

-- The comparison in 6(a) works at every tangent angle θ.
-- Put the final point on the supporting line by solving
-- 2rθ = B + X cot θ. The time to the line is 2θ√(r/g).
theorem brachistochroneSupport (gravity : 0 < g) (depth : 0 ≤ X) (horizontal : 0 ≤ B)
    (inside : θ ∈ Ioo 0 π) :
    2 * θ * (B + X * phaseCotangent θ) ≤ g * brachistochroneDistance g X B ^ 2 := by
  have positive := inside.1
  by_cases ahead : 0 < B + X * phaseCotangent θ
  · let r := (B + X * phaseCotangent θ) / (2 * θ)
    have radius : 0 < r := by unfold r; positivity
    have equality : 2 * r * θ = B + X * phaseCotangent θ := by unfold r; field_simp
    have bound : 2 * θ * √(r / g) ∈ lowerBounds (spatialTravelTimes g X B) := by
      apply lowerBoundByProjection
      rintro a b p ordered ⟨path, origin, finish⟩
      have phase : θ ≤ descentPhase g r a p b := by
        apply supportTimeBound gravity radius ordered path origin inside
        rw [cycloidDifference, finish, equality]
        change B + X * phaseCotangent θ - X * phaseCotangent θ - B ≤ 0
        linarith
      rw [descentPhase, le_div_iff₀ (by positivity : 0 < 2 * √(r / g))] at phase
      linarith
    have lower := bound (brachistochroneTimeAttained gravity depth horizontal)
    have square := pow_le_pow_left₀ (by positivity) lower 2
    apply le_trans _ (mul_le_mul_of_nonneg_left square gravity.le)
    rw [mul_pow, sq_sqrt (by positivity), ← equality]
    apply le_of_eq
    field_simp
  exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt ahead)).trans
    (by positivity)

end
end Zorich.MathematicalAnalysis2.Chapter10
