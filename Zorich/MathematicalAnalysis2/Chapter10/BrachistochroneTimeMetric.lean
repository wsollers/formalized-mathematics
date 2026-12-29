import Zorich.MathematicalAnalysis2.Chapter09.Metrics
import Zorich.MathematicalAnalysis2.Chapter10.TimeSupportTriangle

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Real Chapter09

-- Keep the vertical coordinate separate from the two coordinates
-- in the horizontal plane. Orient each trip from its higher end.
abbrev GravitationalPoint := ℝ × EuclideanSpace ℝ (Fin 2)

def gravitationalDistance (g : ℝ) (P Q : GravitationalPoint) :=
  brachistochroneDistance g |P.1 - Q.1| (dist P.2 Q.2)

variable {g : ℝ} {P Q : GravitationalPoint}

theorem gravitationalDistanceSelf (g : ℝ) (P : GravitationalPoint) :
    gravitationalDistance g P P = 0 := by
  simp [gravitationalDistance, coincidentDescent]

theorem gravitationalDistancePositive (gravity : 0 < g) (different : P ≠ Q) :
    0 < gravitationalDistance g P Q := by
  unfold gravitationalDistance
  by_cases vertical : P.2 = Q.2
  · have down : 0 < |P.1 - Q.1| := abs_pos.mpr (sub_ne_zero.mpr
      (fun same => different (Prod.ext same vertical)))
    rw [vertical, dist_self, freeFallDistance gravity down]
    positivity
  have across := dist_pos.mpr vertical
  exact lt_of_lt_of_le (by positivity)
    (verticalLineTimeBound gravity (abs_nonneg (P.1 - Q.1)) across)

-- PDF 113:25. Supplied solution of §10.6.4 Problem 6(c).
-- Apply the three metric axioms of §9.1. Horizontal distances
-- and absolute height differences obey their respective triangle
-- inequalities, even if the middle point is higher than both ends.
theorem exercise_10_6_6_c (gravity : 0 < g) :
    definition_9_1_1 (gravitationalDistance g) := by
  constructor
  · intro P Q
    exact ⟨fun zero => Classical.byContradiction fun different =>
      (gravitationalDistancePositive gravity different).ne' zero,
      fun same => same ▸ gravitationalDistanceSelf g P⟩
  · intro P Q
    rw [gravitationalDistance, gravitationalDistance, abs_sub_comm, dist_comm]
  intro P Q R
  by_cases same : P = Q
  · subst Q
    rw [gravitationalDistanceSelf, zero_add]
  by_cases other : Q = R
  · subst R
    rw [gravitationalDistanceSelf, add_zero]
  refine timeSupportTriangle gravity (gravitationalDistancePositive gravity same)
    (gravitationalDistancePositive gravity other) rfl rfl (abs_nonneg _) (abs_nonneg _)
    (abs_nonneg _) dist_nonneg dist_nonneg dist_nonneg (dist_triangle P.2 Q.2 R.2)
    (abs_sub_le P.1 Q.1 R.1) ?_ ?_
  · rw [abs_sub_comm P.1 Q.1, abs_sub_comm P.1 R.1]
    exact abs_sub_le Q.1 R.1 P.1
  · rw [abs_sub_comm P.1 Q.1]
    exact abs_sub_le Q.1 P.1 R.1

abbrev BrachistochroneTimeMetric := @exercise_10_6_6_c

end
end Zorich.MathematicalAnalysis2.Chapter10
