import Zorich.MathematicalAnalysis2.Chapter10.ParametrizedBrachistochrone
import Zorich.MathematicalAnalysis2.Chapter10.CycloidGraphRestriction

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Real

-- Part (d) identifies the entire image, even if the minimizing
-- track uses a different parameter interval or has pauses.
theorem minimizingDescentImage {g a b r T : ℝ} {p : descentTrack}
    (gravity : 0 < g) (ordered : a < b) (radius : 0 < r) (early : T ∈ Ioo 0 (2 * π))
    (member : p ∈ descendingTracks g a b (0,0) (descentCycloid r T))
    (minimum : IsMinOn (descentTrackTime g a b)
      (descendingTracks g a b (0,0) (descentCycloid r T)) p) :
    p '' Icc a b = descentCycloid r '' Icc 0 T := by
  obtain ⟨regular, start, finish⟩ := member
  obtain ⟨_, _, covers, trace⟩ := minimizingInitialTrace gravity regular start
    (by rw [start, finish]; exact minimum) (right_mem_Icc.mpr ordered.le)
    radius early finish.symm
  rw [← covers, image_image]
  exact image_congr trace

-- PDF 113:6–9. Supplied solution of §10.6.4 Problem 5(e).
-- Use the point (2,3π) chosen in p111_l26. Take the larger scale
-- there, so that the endpoint lies past the deepest point but
-- before the next cusp. Distinct points at equal depth then
-- rule out every representation of this minimum as y = f(x).
theorem exercise_10_6_5_e {g : ℝ} (gravity : 0 < g) :
    (∃ T : ℝ, 0 < T ∧ ∃ p ∈ descendingTracks g 0 T (0,0) (2,3 * π),
      IsMinOn (descentTrackTime g 0 T) (descendingTracks g 0 T (0,0) (2,3 * π)) p) ∧
    ∀ {a b : ℝ} {p : descentTrack}, a < b →
      p ∈ descendingTracks g a b (0,0) (2,3 * π) →
      IsMinOn (descentTrackTime g a b) (descendingTracks g a b (0,0) (2,3 * π)) p →
      ¬ ∃ f : ℝ → ℝ, ∀ t ∈ Icc a b, (p t).2 = f (p t).1 := by
  obtain ⟨_, _, r, larger, _, T, inside, endpoint⟩ := p111_l26
  have radius := zero_lt_one.trans larger
  have early : T ∈ Ioo 0 (2 * π) := ⟨pi_pos.trans inside.1, inside.2⟩
  rw [← endpoint]
  refine ⟨⟨T, early.1, descentCycloid r, firstArchMinimizes gravity radius early⟩, ?_⟩
  rintro a b p ordered member minimum ⟨f, graph⟩
  have same := minimizingDescentImage gravity ordered radius early member minimum
  apply cycloidBeyondMaximumNotGraph radius inside.1
  refine ⟨f, fun t ht => ?_⟩
  have reached : descentCycloid r t ∈ p '' Icc a b := same.symm ▸ mem_image_of_mem _ ht
  obtain ⟨s, hs, point⟩ := reached
  rw [← point]
  exact graph s hs

abbrev BrachistochroneBeyondMaximum := @exercise_10_6_5_e

end
end Zorich.MathematicalAnalysis2.Chapter10
