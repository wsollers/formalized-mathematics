import Zorich.MathematicalAnalysis2.Chapter10.BrachistochroneBeyondMaximum

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Real MeasureTheory Topology Filter

-- PDF 113:15–16. In the coordinates of Example 3, p = (x,y)
-- is the projection to the vertical plane through P₀ and P₁.
-- Keep the transverse coordinate z as part of the competitor.
def spatialTimeElement (g : ℝ) (p : descentTrack) (z : ℝ → ℝ) (t : ℝ) :=
  √((deriv p t).1 ^ 2 + (deriv p t).2 ^ 2 + deriv z t ^ 2) / √(2 * g * (p t).1)

def spatialDescentTime (g a b : ℝ) (p : descentTrack) (z : ℝ → ℝ) :=
  ∫ t in a..b, spatialTimeElement g p z t

structure SpatialDescent (g a b : ℝ) (P : ℝ × ℝ) (p : descentTrack) (z : ℝ → ℝ) : Prop where
  projected : p ∈ descendingTracks g a b (0,0) P
  continuous : ContinuousOn z (Icc a b)
  start : z a = 0
  finish : z b = 0
  smooth : ∃ E : Set ℝ, E.Finite ∧ ∀ t ∈ Ioo a b, t ∉ E → ContDiffAt ℝ 1 z t
  finiteTime : IntervalIntegrable (spatialTimeElement g p z) volume a b

variable {g a b : ℝ} {p : descentTrack} {z : ℝ → ℝ} {P : ℝ × ℝ}

theorem planarCompetitor (member : p ∈ descendingTracks g a b (0,0) P) :
    SpatialDescent g a b P p 0 ∧ spatialDescentTime g a b p 0 = descentTrackTime g a b p := by
  have same : spatialTimeElement g p 0 = descentTimeElement g p := by
    funext t
    simp [spatialTimeElement, descentTimeElement]
  refine ⟨⟨member, continuousOn_const, rfl, rfl,
    ⟨∅, finite_empty, fun _ _ _ => contDiffAt_const⟩, ?_⟩, ?_⟩
  · rw [same]
    exact member.1.finiteTime
  rw [spatialDescentTime, same]
  rfl

-- The difference of the elapsed times is nonnegative and
-- nondecreasing. If it ends at zero it is identically zero.
theorem noProjectionLoss (track : SpatialDescent g a b P p z)
    (optimal : spatialDescentTime g a b p z ≤ descentTrackTime g a b p)
    {u : ℝ} (member : u ∈ Icc a b) :
    (∫ t in a..u, (spatialTimeElement g p z t - descentTimeElement g p t)) = 0 := by
  let D := fun t => spatialTimeElement g p z t - descentTimeElement g p t
  have nonnegative (t : ℝ) : 0 ≤ D t :=
    sub_nonneg.mpr (div_le_div_of_nonneg_right
      (sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))) (sqrt_nonneg _))
  have finite : IntervalIntegrable D volume a b :=
    track.finiteTime.sub track.projected.1.finiteTime
  have first := finite.mono_set (show uIcc a u ⊆ uIcc a b by
    rw [uIcc_of_le member.1, uIcc_of_le (member.1.trans member.2)]
    exact Icc_subset_Icc_right member.2)
  have last := finite.mono_set (show uIcc u b ⊆ uIcc a b by
    rw [uIcc_of_le member.2, uIcc_of_le (member.1.trans member.2)]
    exact Icc_subset_Icc_left member.1)
  have total : (∫ t in a..b, D t) ≤ 0 := by
    unfold D
    rw [intervalIntegral.integral_sub track.finiteTime track.projected.1.finiteTime]
    exact sub_nonpos.mpr optimal
  rw [← intervalIntegral.integral_add_adjacent_intervals first last] at total
  exact le_antisymm ((le_add_of_nonneg_right
    (intervalIntegral.integral_nonneg member.2 (fun t _ => nonnegative t))).trans total)
    (intervalIntegral.integral_nonneg member.1 (fun t _ => nonnegative t))

end
end Zorich.MathematicalAnalysis2.Chapter10
