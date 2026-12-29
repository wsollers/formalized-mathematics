import Zorich.MathematicalAnalysis2.Chapter10.DeepestPointInfimum

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Real

-- PDF 113:10–14. Supplied solution of §10.6.4 Problem 5(f).
-- For the endpoint (2,π), the fastest track has a continuous
-- graph whose slope ceases to be finite just at the endpoint.
-- In the C¹ class the greatest lower bound is not attained.
theorem exercise_10_6_5_f {g : ℝ} (gravity : 0 < g) :
    let family := descendingTracks g 0 π (0,0) (2,π)
    let times := travelTime g '' deepestPointCompetitors
    descentCycloid 1 ∈ family ∧ IsMinOn (descentTrackTime g 0 π) family (descentCycloid 1) ∧
    (∀ {a b : ℝ} {p : descentTrack}, a < b →
      p ∈ descendingTracks g a b (0,0) (2,π) →
      IsMinOn (descentTrackTime g a b) (descendingTracks g a b (0,0) (2,π)) p →
      p '' Icc a b = (fun x => (x, deepestPointGraph x)) '' Icc 0 2) ∧
    ContinuousOn deepestPointGraph (Icc 0 2) ∧
    ¬ ContDiffOn ℝ 1 deepestPointGraph (Icc 0 2) ∧
    IsGLB times (sInf times) ∧ sInf times ∉ times := by
  intro family times
  have early : π ∈ Ioo 0 (2 * π) := ⟨pi_pos, by linarith [pi_pos]⟩
  have fastest := firstArchMinimizes gravity zero_lt_one early
  dsimp only at fastest
  rw [unitCycloidDeepest] at fastest
  have bound := deepestPointTimeInfimum g
  refine ⟨fastest.1, fastest.2, ?_, ?_, ?_, bound, ?_⟩
  · intro a b p ordered member minimum
    rw [← unitCycloidDeepest] at member minimum
    exact (minimizingDescentImage gravity ordered zero_lt_one early member minimum).trans
      deepestPointImage
  · unfold deepestPointGraph
    fun_prop
  · intro regular
    exact deepestPointNoDerivative (regular.differentiableOn one_ne_zero 2
      (right_mem_Icc.mpr (by norm_num)))
  · rintro ⟨f, fixed, equal⟩
    apply deepestPointNoMinimum gravity fixed
    intro h admissible
    change travelTime g f ≤ travelTime g h
    rw [equal]
    exact bound.1 (mem_image_of_mem _ admissible)

abbrev ContinuousBrachistochroneWithoutSmoothMinimum := @exercise_10_6_5_f

end
end Zorich.MathematicalAnalysis2.Chapter10
