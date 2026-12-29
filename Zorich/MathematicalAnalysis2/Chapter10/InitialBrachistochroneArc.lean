import Zorich.MathematicalAnalysis2.Chapter10.GraphAsDescentTrack

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set

variable {a b z g A B : ℝ} {P₀ P P₁ : ℝ × ℝ}

-- PDF 112:50–52. In the C¹ graph problem of Example 3, keep
-- the graph comparison class. The initial graph traces precisely
-- the initial arc and needs exactly the elapsed time to P.
theorem initialGraphBrachistochrone (gravity : 0 < g) (down : 0 < b)
    {f : differentiableCurves 0 b} (fixed : f ∈ fixedEndpointCurves down.le A B)
    (minimum : IsMinOn (travelTime g) (fixedEndpointCurves down.le A B) f)
    (point : P ∈ graphAsDescentTrack f '' Icc 0 b) :
    ∃ depth : 0 ≤ P.1, ∃ arc : differentiableCurves 0 P.1,
      EqOn (graphAsDescentTrack arc) (graphAsDescentTrack f) (Icc 0 P.1) ∧
      travelTime g arc = descentTime g f P.1 ∧
      arc ∈ fixedEndpointCurves depth A P.2 ∧
      IsMinOn (travelTime g) (fixedEndpointCurves depth A P.2) arc := by
  obtain ⟨x, inside, rfl⟩ := point
  exact ⟨inside.1, initialDescentGraph inside.2 f, initialTrackAgrees inside f,
    initialDescentTime inside g f, initialGraphMinimum gravity down fixed minimum inside⟩

-- The same assertion for arbitrary parametrized tracks. For
-- every occurrence of P on the minimizing arc, replacing its
-- initial arc by any faster track would shorten the whole trip.
theorem initialArcAtParameter {p : descentTrack}
    (path : p ∈ descendingTracks g a b P₀ P₁)
    (minimum : IsMinOn (descentTrackTime g a b) (descendingTracks g a b P₀ P₁) p)
    (member : z ∈ Icc a b) (point : p z = P) :
    p ∈ descendingTracks g a z P₀ P ∧
    IsMinOn (descentTrackTime g a z) (descendingTracks g a z P₀ P) p ∧
    ∀ u v : ℝ, u < v → ∀ q ∈ descendingTracks g u v P₀ P,
      descentTrackTime g a z p ≤ descentTrackTime g u v q := by
  obtain ⟨admissible, rfl, rfl⟩ := path
  subst P
  obtain ⟨arc, least⟩ := initialTrackMinimum admissible minimum member
  exact ⟨arc, least, fun _ _ ordered _ candidate =>
    initialTrackComparison admissible minimum member ordered candidate⟩

-- PDF 112:50–52. Supplied solution of §10.6.4 Problem 5(c).
-- The same path p on the shorter parameter interval represents
-- the arc from P₀ to P. The endpoint cases are included.
theorem exercise_10_6_5_c {p : descentTrack}
    (path : p ∈ descendingTracks g a b P₀ P₁)
    (minimum : IsMinOn (descentTrackTime g a b) (descendingTracks g a b P₀ P₁) p)
    (point : P ∈ p '' Icc a b) :
    ∃ z ∈ Icc a b, p z = P ∧
      p ∈ descendingTracks g a z P₀ P ∧
      IsMinOn (descentTrackTime g a z) (descendingTracks g a z P₀ P) p ∧
      ∀ u v : ℝ, u < v → ∀ q ∈ descendingTracks g u v P₀ P,
        descentTrackTime g a z p ≤ descentTrackTime g u v q := by
  obtain ⟨t, member, visit⟩ := point
  exact ⟨t, member, visit, initialArcAtParameter path minimum member visit⟩

abbrev InitialArcOfBrachistochrone := @exercise_10_6_5_c

end
end Zorich.MathematicalAnalysis2.Chapter10
