import Zorich.MathematicalAnalysis2.Chapter10.MovingCycloid

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set

variable {g u b A B : ℝ} {f : differentiableCurves 0 b}

-- The shifted form of (10.86) is also sufficient in the class
-- of graphs of Example 3. In fact the minimum is strict.
theorem movingBrachistochroneCriterion (gravity : 0 < g) (moving : 0 < u)
    (ordered : 0 < b) (separate : A ≠ B)
    (fixed : f ∈ fixedEndpointCurves ordered.le A B) :
    IsMinOn (movingTravelTime g u) (fixedEndpointCurves ordered.le A B) f ↔
      ∃ c : ℝ, c ≠ 0 ∧ ∀ x ∈ Icc 0 b,
        graphSpeedSlope (curveIntegrand f.val.2 x) =
          c * Real.sqrt (x + releaseHeight g u) := by
  constructor
  · exact fun minimum => movingDescentSlope gravity moving ordered separate fixed
      (Or.inl minimum.localize)
  rintro ⟨c, _, slope⟩ k admissible
  by_cases same : k = f
  · change movingTravelTime g u f ≤ movingTravelTime g u k
    rw [same]
  have constant (x : ℝ) (inside : x ∈ Icc 0 b) :
      movingTimeWeight g u x * graphSpeedSlope (curveIntegrand f.val.2 x) =
        c / Real.sqrt (2 * g) := by
    have positive := Real.sqrt_pos.mpr
      (add_pos_of_nonneg_of_pos inside.1 (releaseHeightPositive gravity moving))
    rw [movingTimeWeight, shiftedDepthIdentity gravity, Real.sqrt_mul (by positivity),
      slope x inside]
    field_simp
  exact (movingTimeStrictMinimum gravity moving ordered fixed constant admissible same).le

theorem movingExtremalStrictMinimum (gravity : 0 < g) (moving : 0 < u)
    (ordered : 0 < b)
    (fixed : f ∈ fixedEndpointCurves ordered.le A B)
    (extremum : affineExtremum (movingTravelTime g u) (fixedEndpointCurves ordered.le A B) f) :
    ∀ k : differentiableCurves 0 b, k ∈ fixedEndpointCurves ordered.le A B → k ≠ f →
      movingTravelTime g u f < movingTravelTime g u k := by
  obtain ⟨K, equation⟩ := movingEulerEquation gravity moving ordered fixed extremum
  have constant (x : ℝ) (inside : x ∈ Icc 0 b) :
      movingTimeWeight g u x * graphSpeedSlope (curveIntegrand f.val.2 x) = K := by
    rw [movingTimeWeight, mul_comm, ← div_eq_mul_inv]
    exact (equation x inside).1
  exact fun _ admissible different =>
    movingTimeStrictMinimum gravity moving ordered fixed constant admissible different

-- PDF 112:47–49. Supplied solution of §10.6.4 Problem 5(b).
-- The nonzero initial speed changes the equation in the original
-- coordinates and rules out a from-rest extremal. Relative to the
-- level of zero kinetic energy the cycloid equation is the same.
theorem exercise_10_6_5_b (gravity : 0 < g) (moving : 0 < u)
    (ordered : 0 < b) (separate : A ≠ B)
    (fixed : f ∈ fixedEndpointCurves ordered.le A B)
    (extremum : affineExtremum (movingTravelTime g u) (fixedEndpointCurves ordered.le A B) f) :
    let h := releaseHeight g u
    0 < h ∧
    (¬ affineExtremum (travelTime (x₁ := b) g) (fixedEndpointCurves ordered.le A B) f) ∧
    ∃ c : ℝ, c ≠ 0 ∧ 0 < cycloidScale c ∧
      let t := fun x => 2 * movingAngle c h x
      let shift := A - descentPrimitive c (movingAngle c h 0)
      t 0 ≠ 0 ∧ ∀ x ∈ Icc 0 b,
        graphSpeedSlope (curveIntegrand f.val.2 x) = c * Real.sqrt (x + h) ∧
        x = cycloidDepth (cycloidScale c) (t x) - h ∧
        curveIntegrand f.val.1 x = cycloidHorizontal (cycloidScale c) shift (t x) := by
  intro h
  have positive : 0 < h := releaseHeightPositive gravity moving
  obtain ⟨c, scale, slope⟩ := movingDescentSlope gravity moving ordered separate fixed extremum
  obtain ⟨initial, coordinates⟩ := movingCycloidCoordinates ordered positive scale fixed slope
  have radius : 0 < cycloidScale c := by unfold cycloidScale; positivity
  refine ⟨positive, distinctMovingDescent gravity ordered separate fixed positive scale slope,
    c, scale, radius, initial, fun x hx => ⟨slope x hx, coordinates x hx⟩⟩

abbrev BrachistochroneWithInitialSpeed := @exercise_10_6_5_b

end
end Zorich.MathematicalAnalysis2.Chapter10
