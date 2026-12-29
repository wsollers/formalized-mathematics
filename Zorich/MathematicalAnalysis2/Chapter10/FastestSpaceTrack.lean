import Zorich.MathematicalAnalysis2.Chapter10.TransverseVelocity
import Mathlib.Analysis.Calculus.FDeriv.Measurable

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Real MeasureTheory Filter

variable {g a b : ℝ} {p : descentTrack} {z : ℝ → ℝ} {P : ℝ × ℝ}

theorem projectionDensityBound (g : ℝ) (p : descentTrack) (z : ℝ → ℝ) (t : ℝ) :
    descentTimeElement g p t ≤ spatialTimeElement g p z t :=
  div_le_div_of_nonneg_right (sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))) (sqrt_nonneg _)

-- Requiring finite travel time for the planar projection in
-- SpatialDescent does not restrict the class of competitors.
theorem projectionTimeFinite (ordered : a < b) (continuous : ContinuousOn p (Icc a b))
    (finite : IntervalIntegrable (spatialTimeElement g p z) volume a b) :
    IntervalIntegrable (descentTimeElement g p) volume a b := by
  apply finite.mono_fun'
  · rw [uIoc_of_le ordered.le]
    have position : AEMeasurable p (volume.restrict (Ioc a b)) :=
      ((continuous.mono Ioc_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioc).aemeasurable
    have velocity := measurable_deriv p
    exact ((((velocity.fst.pow_const 2).add (velocity.snd.pow_const 2)).sqrt).aemeasurable.div
      ((aemeasurable_const.mul position.fst).sqrt)).aestronglyMeasurable
  · exact Eventually.of_forall fun t => by
      change ‖descentTimeElement g p t‖ ≤ spatialTimeElement g p z t
      rw [Real.norm_of_nonneg (show 0 ≤ descentTimeElement g p t from
        div_nonneg (sqrt_nonneg _) (sqrt_nonneg _))]
      exact projectionDensityBound g p z t

def FastestSpaceTrack (g a b : ℝ) (P : ℝ × ℝ) (p : descentTrack) (z : ℝ → ℝ) : Prop :=
  SpatialDescent g a b P p z ∧ ∀ q w, SpatialDescent g a b P q w →
    spatialDescentTime g a b p z ≤ spatialDescentTime g a b q w

theorem projectionTimeBound (ordered : a < b) (track : SpatialDescent g a b P p z) :
    descentTrackTime g a b p ≤ spatialDescentTime g a b p z :=
  intervalIntegral.integral_mono_on ordered.le track.projected.1.finiteTime track.finiteTime
    (fun t _ => projectionDensityBound g p z t)

theorem fastestProjection (gravity : 0 < g) (ordered : a < b)
    (fastest : FastestSpaceTrack g a b P p z) :
    IsMinOn (descentTrackTime g a b) (descendingTracks g a b (0,0) P) p ∧
    ∀ t ∈ Icc a b, z t = 0 := by
  have compare (q : descentTrack) (member : q ∈ descendingTracks g a b (0,0) P) :
      spatialDescentTime g a b p z ≤ descentTrackTime g a b q := by
    obtain ⟨competitor, same⟩ := planarCompetitor member
    exact (fastest.2 q 0 competitor).trans_eq same
  exact ⟨fun q member => (projectionTimeBound ordered fastest.1).trans (compare q member),
    transverseDisplacementZero gravity fastest.1 (compare p fastest.1.projected)⟩

-- The minimizing spatial problem is nonempty. Give the
-- first-arch minimum of part (d) zero transverse coordinate.
theorem fastestSpaceTrackExists (gravity : 0 < g) (down : 0 < P.1) (across : 0 < P.2) :
    ∃ T : ℝ, 0 < T ∧ ∃ p z, FastestSpaceTrack g 0 T P p z := by
  obtain ⟨T, early, r, radius, finish⟩ := firstArchCandidate down across
  change descentCycloid r T = P at finish
  obtain ⟨member, minimum⟩ := firstArchMinimizes gravity radius early
  rw [finish] at member minimum
  obtain ⟨trial, time⟩ := planarCompetitor member
  refine ⟨T, early.1, descentCycloid r, 0, trial, fun q w competitor => ?_⟩
  rw [time]
  exact le_trans (minimum competitor.projected) (projectionTimeBound early.1 competitor)

end
end Zorich.MathematicalAnalysis2.Chapter10
