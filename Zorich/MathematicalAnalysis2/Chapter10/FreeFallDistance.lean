import Zorich.MathematicalAnalysis2.Chapter10.VerticalLineDistance

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Real Filter Topology MeasureTheory

variable {g X : ℝ}

-- PDF 113:23–24. Include the exceptional line through P₀.
-- A vertical free fall, timed quadratically on [0,1], has
-- the constant time element √(2X/g).
theorem freeFallTimeAvailable (gravity : 0 < g) (down : 0 < X) :
    √(2 * X / g) ∈ spatialTravelTimes g X 0 := by
  let p : descentTrack := fun t => (X * t ^ 2, 0)
  have regular : ContDiff ℝ 1 p := by unfold p; fun_prop
  have density : EqOn (descentTimeElement g p) (fun _ => √(2 * X / g)) (uIoo 0 1) := by
    rw [uIoo_of_le zero_le_one]
    intro t ht
    have positive := ht.1
    have velocity : HasDerivAt p (X * (2 * t), 0) t := by
      have depth := (hasDerivAt_pow 2 t).const_mul X
      norm_num at depth
      exact depth.prodMk (hasDerivAt_const t (0 : ℝ))
    rw [descentTimeElement, velocity.deriv]
    change √((X * (2 * t)) ^ 2 + 0 ^ 2) / √(2 * g * (X * t ^ 2)) = √(2 * X / g)
    rw [← sqrt_div (by positivity)]
    congr 1
    field_simp
    ring
  have path : AdmissibleDescent g 0 1 p := by
    refine ⟨regular.continuous.continuousOn, fun t _ => mul_nonneg down.le (sq_nonneg t),
      ⟨∅, finite_empty, fun t ht _ => ?_⟩, intervalIntegrable_const.congr_uIoo density.symm⟩
    exact ⟨mul_pos down (sq_pos_of_pos ht.1), regular.contDiffAt⟩
  have member : p ∈ descendingTracks g 0 1 (0,0) (X,0) :=
    ⟨path, by simp [p], by simp [p]⟩
  obtain ⟨trial, time⟩ := planarCompetitor member
  refine ⟨0, 1, zero_le_one, p, 0, trial, time.trans ?_⟩
  rw [descentTrackTime, intervalIntegral.integral_congr_uIoo density]
  simp

-- In the vertical limit the factor θ cot θ tends to one.
-- This is used again for the support inequalities in part (c).
theorem phaseCotangentLimit :
    Tendsto (fun θ : ℝ => cos θ / (sin θ / θ)) (𝓝[>] 0) (𝓝 1) := by
  have sine : Tendsto (fun θ : ℝ => sin θ / θ) (𝓝[>] 0) (𝓝 1) := by
    have slope := (hasDerivAt_sin 0).tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)
    rw [cos_zero] at slope
    apply slope.congr'
    exact Eventually.of_forall fun t => by simp [slope_def_field]
  have cosine : Tendsto cos (𝓝[>] 0) (𝓝 1) := by
    simpa using ((continuous_cos.tendsto 0).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
  have ratio := cosine.div sine one_ne_zero
  rw [div_one] at ratio
  exact ratio

-- Use the supporting line of 6(a) through (X,0), then let
-- its angle decrease to zero. This proves the lower bound
-- for arbitrary spatial competitors without monotone depth.
theorem freeFallDistance (gravity : 0 < g) (down : 0 < X) :
    brachistochroneDistance g X 0 = √(2 * X / g) := by
  refine IsLeast.csInf_eq ⟨freeFallTimeAvailable gravity down, lowerBoundByProjection ?_⟩
  rintro a b p ordered ⟨path, start, finish⟩
  have limit : Tendsto (fun θ => √(2 * X / g * (cos θ / (sin θ / θ)))) (𝓝[>] 0)
      (𝓝 (√(2 * X / g))) := by
    simpa using ((tendsto_const_nhds (x := 2 * X / g)).mul
      phaseCotangentLimit).sqrt
  apply le_of_tendsto limit
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pi_div_two_pos)]
    with θ positive small
  change 0 < θ at positive
  change θ < π / 2 at small
  have sinPos := sin_pos_of_pos_of_lt_pi positive (by linarith [pi_pos])
  have cosPos := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], small⟩
  let r := X * cos θ / (2 * θ * sin θ)
  have radius : 0 < r := by unfold r; positivity
  have phase : θ ≤ descentPhase g r a p b := by
    apply supportTimeBound gravity radius ordered path start ⟨positive, by linarith [pi_pos]⟩
    rw [finish, cycloidDifference, phaseCotangent]
    change 2 * r * θ - X * (cos θ / sin θ) - 0 ≤ 0
    apply le_of_eq
    unfold r
    field_simp
    ring
  rw [descentPhase, le_div_iff₀ (by positivity : 0 < 2 * √(r / g))] at phase
  have square : (θ * (2 * √(r / g))) ^ 2 = 2 * X / g * (cos θ / (sin θ / θ)) := by
    rw [mul_pow, mul_pow, sq_sqrt (by positivity)]
    unfold r
    field_simp
  rw [← square, sqrt_sq (by positivity)]
  exact phase

end
end Zorich.MathematicalAnalysis2.Chapter10
