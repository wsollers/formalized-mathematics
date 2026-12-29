import Zorich.MathematicalAnalysis2.Chapter10.BrachistochroneDistance

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Real

variable {g X B r T : ℝ}

-- PDF 113:17–22. At equal heights the full first arch is
-- needed. Use an angle strictly between the alleged arrival
-- phase and π to avoid the singular cotangent at π itself.
theorem closedArchTimeLeast (gravity : 0 < g) (radius : 0 < r)
    (early : T ∈ Ioc 0 (2 * π)) (finish : descentCycloid r T = (X,B)) :
    IsLeast (spatialTravelTimes g X B) (T * √(r / g)) := by
  refine ⟨firstArchTimeAvailable gravity radius early finish, lowerBoundByProjection ?_⟩
  rintro a b p ordered ⟨path, start, last⟩
  have lower : T / 2 ≤ descentPhase g r a p b := by
    rcases early.2.eq_or_lt with final | before
    · subst T
      by_contra! sooner
      have positive := phaseMonotone path r (left_mem_Icc.mpr ordered)
        (right_mem_Icc.mpr ordered) ordered
      rw [phaseStart] at positive
      obtain ⟨θ, later, inside⟩ := exists_between
        (show descentPhase g r a p b < π by linarith)
      apply later.not_ge
      apply supportTimeBound gravity radius ordered path start ⟨positive.trans_lt later, inside⟩
      rw [last, ← finish]
      simp only [cycloidDifference, descentCycloid, cos_two_pi, sin_two_pi,
        sub_self, mul_zero, zero_mul, sub_zero]
      nlinarith [mul_lt_mul_of_pos_left inside radius]
    exact noEarlierArrival gravity radius path start ordered
      ⟨by linarith [early.1], by linarith⟩
      (by rw [show 2 * (T / 2) = T by ring, finish, last])
  rw [descentPhase, le_div_iff₀ (by positivity : 0 < 2 * √(r / g))] at lower
  linarith

theorem firstArchDistance (gravity : 0 < g) (radius : 0 < r)
    (early : T ∈ Ioc 0 (2 * π)) (finish : descentCycloid r T = (X,B)) :
    brachistochroneDistance g X B = T * √(r / g) :=
  (closedArchTimeLeast gravity radius early finish).csInf_eq

theorem levelCycloidEndpoint (B : ℝ) :
    descentCycloid (B / (2 * π)) (2 * π) = (0,B) := by
  simp [descentCycloid, div_mul_cancel₀ _ (by positivity : 2 * π ≠ 0)]

theorem distanceAttained (gravity : 0 < g) (depth : 0 ≤ X) (across : 0 < B) :
    brachistochroneDistance g X B ∈ spatialTravelTimes g X B := by
  obtain ⟨T, early, r, radius, finish⟩ :
      ∃ T ∈ Ioc 0 (2 * π), ∃ r : ℝ, 0 < r ∧ descentCycloid r T = (X,B) := by
    rcases depth.eq_or_lt with same | down
    · subst X
      exact ⟨2 * π, ⟨by positivity, le_rfl⟩, B / (2 * π), by positivity, levelCycloidEndpoint B⟩
    obtain ⟨T, inside, r, radius, finish⟩ := firstArchCandidate down across
    exact ⟨T, Ioo_subset_Ioc_self inside, r, radius, finish⟩
  rw [firstArchDistance gravity radius early finish]
  exact firstArchTimeAvailable gravity radius early finish

end
end Zorich.MathematicalAnalysis2.Chapter10
