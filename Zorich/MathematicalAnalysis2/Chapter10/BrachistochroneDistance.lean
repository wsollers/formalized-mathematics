import Zorich.MathematicalAnalysis2.Chapter10.SmoothSpatialBrachistochrone
import Zorich.MathematicalAnalysis2.Chapter10.FirstArchTrack

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Real MeasureTheory

-- PDF 113:17–22. Orient the descent from the higher point,
-- and use the vertical plane of Example 3. Here X is the
-- nonnegative difference of levels and B the horizontal distance.
-- The interval can be a singleton for coincident points.
def spatialTravelTimes (g X B : ℝ) : Set ℝ :=
  {τ | ∃ a b : ℝ, a ≤ b ∧ ∃ p z, SpatialDescent g a b (X,B) p z ∧
    spatialDescentTime g a b p z = τ}

def brachistochroneDistance (g X B : ℝ) := sInf (spatialTravelTimes g X B)

variable {g X B r T : ℝ}

theorem spatialTravelTimesNonnegative (g X B : ℝ) :
    0 ∈ lowerBounds (spatialTravelTimes g X B) := by
  rintro _ ⟨a, b, ordered, p, z, _, rfl⟩
  exact intervalIntegral.integral_nonneg ordered (fun _ _ =>
    div_nonneg (sqrt_nonneg _) (sqrt_nonneg _))

theorem coincidentTimeAvailable (g : ℝ) : 0 ∈ spatialTravelTimes g 0 0 := by
  have trivial : AdmissibleDescent g 0 0 0 :=
    ⟨continuousOn_const, fun _ _ => le_rfl, ⟨∅, finite_empty, fun _ h =>
      False.elim ((lt_irrefl _) (h.1.trans h.2))⟩, by simp⟩
  have point : 0 ∈ descendingTracks g 0 0 (0,0) (0,0) := ⟨trivial, rfl, rfl⟩
  exact ⟨0, 0, le_rfl, 0, 0, (planarCompetitor point).1, by simp [spatialDescentTime]⟩

theorem coincidentDescent (g : ℝ) : brachistochroneDistance g 0 0 = 0 :=
  IsLeast.csInf_eq ⟨coincidentTimeAvailable g, spatialTravelTimesNonnegative g 0 0⟩

-- For a line through P₀ even a nonzero vertical drop admits
-- a competitor. Thus no convention for the infimum of the
-- empty set enters the zero-distance case of Problem 6(a).
theorem verticalTravelTimesNonempty (gravity : 0 < g) (depth : 0 < X) :
    (spatialTravelTimes g X 0).Nonempty := by
  let line : differentiableCurves 0 X := 0
  obtain ⟨regular, time⟩ := graphTrackTime gravity depth line
  have start : graphAsDescentTrack line 0 = (0,0) :=
    Prod.ext rfl (curveIntegrandAt _ (left_mem_Icc.mpr depth.le))
  have finish : graphAsDescentTrack line X = (X,0) :=
    Prod.ext rfl (curveIntegrandAt _ (right_mem_Icc.mpr depth.le))
  have member : graphAsDescentTrack line ∈ descendingTracks g 0 X (0,0) (X,0) :=
    ⟨regular, start, finish⟩
  obtain ⟨trial, same⟩ := planarCompetitor member
  exact ⟨travelTime g line, 0, X, depth.le, _, 0, trial, same.trans time⟩

-- Project spatial competitors before comparing their times.
theorem lowerBoundByProjection {L : ℝ}
    (bound : ∀ {a b : ℝ} {p : descentTrack}, a ≤ b →
      p ∈ descendingTracks g a b (0,0) (X,B) → L ≤ descentTrackTime g a b p) :
    L ∈ lowerBounds (spatialTravelTimes g X B) := by
  rintro _ ⟨a, b, ordered, p, z, track, rfl⟩
  refine (bound ordered track.projected).trans ?_
  rcases ordered.eq_or_lt with rfl | strict
  · simp [descentTrackTime, spatialDescentTime]
  exact projectionTimeBound strict track

theorem firstArchTimeAvailable (gravity : 0 < g) (radius : 0 < r)
    (early : T ∈ Ioc 0 (2 * π)) (finish : descentCycloid r T = (X,B)) :
    T * √(r / g) ∈ spatialTravelTimes g X B := by
  obtain ⟨path, time⟩ := closedFirstArchTrack gravity radius early
  have member : descentCycloid r ∈ descendingTracks g 0 T (0,0) (X,B) :=
    ⟨path, by simp [descentCycloid], finish⟩
  obtain ⟨trial, same⟩ := planarCompetitor member
  exact ⟨0, T, early.1.le, _, 0, trial, same.trans time⟩

end
end Zorich.MathematicalAnalysis2.Chapter10
