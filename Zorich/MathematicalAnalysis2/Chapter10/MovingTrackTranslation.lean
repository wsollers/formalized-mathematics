import Zorich.MathematicalAnalysis2.Chapter10.MovingDescentTime

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set MeasureTheory

variable {g u a b : ℝ}

-- PDF 112:47–49. The change of vertical origin does not depend
-- on the graph assumption of Example 3. Allow a parameter t,
-- with depth X(t) and horizontal coordinate Y(t) on [a,b].
abbrev planeTrack (a b : ℝ) := differentiableCurves a b × differentiableCurves a b

def trackSpeed (p : planeTrack a b) (t : ℝ) :=
  Real.sqrt (curveIntegrand p.1.val.2 t ^ 2 + curveIntegrand p.2.val.2 t ^ 2)

def raiseDepthOrigin (h : ℝ) (p : planeTrack a b) : planeTrack a b := by
  let X : ScalarCurve ℝ a b := p.1.val.1 + ContinuousMap.const _ h
  refine (⟨(X, p.1.val.2), ?_⟩, p.2)
  intro t
  apply ((p.1.property t).add_const h).congr_of_mem _ t.property
  intro x inside
  change curveIntegrand X x = curveIntegrand p.1.val.1 x + h
  rw [curveIntegrandAt _ inside, curveIntegrandAt _ inside]
  rfl

def trackTimeDensity (g u : ℝ) (p : planeTrack a b) (t : ℝ) :=
  movingTimeWeight g u (curveIntegrand p.1.val.1 t) * trackSpeed p t

def trackTravelTime (g u : ℝ) (p : planeTrack a b) :=
  ∫ t in a..b, trackTimeDensity g u p t

-- The depth gains h, the arc element stays fixed, and the
-- time density becomes the one with zero kinetic energy at
-- the new origin. This origin need not lie on the given arc.
theorem movingTrackTranslation (gravity : 0 < g) (u : ℝ) (p : planeTrack a b) :
    let q := raiseDepthOrigin (releaseHeight g u) p
    EqOn (curveIntegrand q.1.val.1)
      (fun t => curveIntegrand p.1.val.1 t + releaseHeight g u) (Icc a b) ∧
    trackSpeed q = trackSpeed p ∧
    EqOn (trackTimeDensity g 0 q) (trackTimeDensity g u p) (Icc a b) := by
  intro q
  have shift : EqOn (curveIntegrand q.1.val.1)
      (fun t => curveIntegrand p.1.val.1 t + releaseHeight g u) (Icc a b) := by
    intro t member
    simp only [curveIntegrandAt _ member]
    rfl
  have unchanged : trackSpeed q = trackSpeed p := rfl
  refine ⟨shift, unchanged, ?_⟩
  intro t member
  simp only [trackTimeDensity, movingTimeWeight, zero_pow (by decide : 2 ≠ 0), zero_add,
    unchanged, shift member]
  rw [shiftedDepthIdentity gravity u]

-- Restrict to any admissible family of tracks with finite time.
-- Translation preserves all comparisons in that family, including
-- when the depth turns around.
theorem movingTrackMinimum (ordered : a ≤ b) (gravity : 0 < g) (u : ℝ)
    (family : Set (planeTrack a b))
    (finite : ∀ p ∈ family, IntervalIntegrable (trackTimeDensity g u p) volume a b)
    (p : planeTrack a b) :
    let shift := raiseDepthOrigin (a := a) (b := b) (releaseHeight g u)
    (∀ q ∈ shift '' family, IntervalIntegrable (trackTimeDensity g 0 q) volume a b) ∧
    (IsMinOn (trackTravelTime g u) family p ↔
      IsMinOn (trackTravelTime g 0) (shift '' family) (shift p)) := by
  intro shift
  have density (r : planeTrack a b) :
      EqOn (trackTimeDensity g 0 (shift r)) (trackTimeDensity g u r) (uIcc a b) := by
    rw [uIcc_of_le ordered]
    exact (movingTrackTranslation gravity u r).2.2
  have time (r : planeTrack a b) : trackTravelTime g 0 (shift r) = trackTravelTime g u r :=
    intervalIntegral.integral_congr (density r)
  constructor
  · rintro _ ⟨r, admissible, rfl⟩
    exact (finite r admissible).congr ((density r).symm.mono uIoc_subset_uIcc)
  constructor
  · rintro minimum _ ⟨r, admissible, rfl⟩
    change trackTravelTime g 0 (shift p) ≤ trackTravelTime g 0 (shift r)
    rw [time, time]
    exact minimum admissible
  intro minimum r admissible
  have result : trackTravelTime g 0 (shift p) ≤ trackTravelTime g 0 (shift r) :=
    minimum (mem_image_of_mem shift admissible)
  rw [time, time] at result
  exact result

end
end Zorich.MathematicalAnalysis2.Chapter10
