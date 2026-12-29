import Zorich.MathematicalAnalysis2.Chapter10.DescentMinimum

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set

variable {b z g A B : ℝ} {f : differentiableCurves 0 b}

-- PDF 112:50–52. Restrict both coordinates of the C¹ data.
-- At the new right endpoint the restricted derivative is one-sided.
def initialCurveData (last : z ≤ b) (F : ScalarCurve ℝ 0 b) : ScalarCurve ℝ 0 z :=
  ⟨_, continuousOn_iff_continuous_restrict.mp
    ((curveIntegrandContinuous F).mono (Icc_subset_Icc_right last))⟩

theorem initialCurveValue (last : z ≤ b) (F : ScalarCurve ℝ 0 b) {x : ℝ}
    (member : x ∈ Icc 0 z) :
    curveIntegrand (initialCurveData last F) x = curveIntegrand F x :=
  curveIntegrandAt _ member

def initialDescentGraph (last : z ≤ b) (f : differentiableCurves 0 b) :
    differentiableCurves 0 z := by
  refine ⟨(initialCurveData last f.val.1, initialCurveData last f.val.2), ?_⟩
  intro x
  have subset : Icc 0 z ⊆ Icc 0 b := Icc_subset_Icc_right last
  change HasDerivWithinAt (curveIntegrand (initialCurveData last f.val.1))
    (curveIntegrand f.val.2 x) (Icc 0 z) x
  rw [curveIntegrandAt _ (subset x.property)]
  exact ((f.property ⟨x, subset x.property⟩).mono subset).congr_of_mem
    (fun _ member => initialCurveValue _ _ member) x.property

theorem initialDescentTime (member : z ∈ Icc 0 b) (g : ℝ) (f : differentiableCurves 0 b) :
    travelTime g (initialDescentGraph member.2 f) = descentTime g f z := by
  unfold travelTime descentTime
  congr 1
  apply intervalIntegral.integral_congr
  intro x inside
  rw [uIcc_of_le member.1] at inside
  simp only [descentIntegrand, show (initialDescentGraph member.2 f).val.2 =
    initialCurveData member.2 f.val.2 from rfl, initialCurveValue _ _ inside]

theorem initialDescentStationarity (member : z ∈ Icc 0 b) (f : differentiableCurves 0 b)
    {c : ℝ} (stationary : ∀ x ∈ Ioc 0 b, weightedSlope f x = c) :
    ∀ x ∈ Ioc 0 z, weightedSlope (initialDescentGraph member.2 f) x = c := by
  intro x inside
  have same : curveIntegrand (initialDescentGraph member.2 f).val.2 x =
      curveIntegrand f.val.2 x :=
    initialCurveValue member.2 f.val.2 (Ioc_subset_Icc_self inside)
  rw [← stationary x ⟨inside.1, inside.2.trans member.2⟩, weightedSlope_eq, weightedSlope_eq,
    slopeCoefficient, slopeCoefficient, Function.comp_apply, Function.comp_apply,
    (graphLengthPartials _).2, (graphLengthPartials _).2]
  exact congrArg (fun p => depthWeight x * graphSpeedSlope p) same

-- Even without a condition on the slope at P, the restricted
-- Euler equation yields a minimum in the new comparison class.
theorem initialGraphMinimum (gravity : 0 < g) (down : 0 < b)
    (fixed : f ∈ fixedEndpointCurves down.le A B)
    (minimum : IsMinOn (travelTime g) (fixedEndpointCurves down.le A B) f)
    (member : z ∈ Icc 0 b) :
    let arc := initialDescentGraph member.2 f
    let endpoints := fixedEndpointCurves member.1 A (curveIntegrand f.val.1 z)
    arc ∈ endpoints ∧ IsMinOn (travelTime g) endpoints arc := by
  intro arc endpoints
  have start : curveIntegrand f.val.1 0 = A :=
    (curveIntegrandAt f.val.1 (left_mem_Icc.mpr down.le)).trans fixed.1
  have boundary : arc ∈ endpoints := ⟨start, rfl⟩
  refine ⟨boundary, ?_⟩
  rcases member.1.eq_or_lt with zero | positive
  · intro k _
    change travelTime g arc ≤ travelTime g k
    subst z
    simp [travelTime, descentTime]
  have extremum := (p110_l05 gravity down (fixedEndpointCurves down.le A B) f).mp
    (Or.inl minimum.localize)
  obtain ⟨c, stationary⟩ := descentStationarity down fixed extremum
  exact descentMinimumOfStationarity gravity positive boundary
    (initialDescentStationarity member f stationary)

end
end Zorich.MathematicalAnalysis2.Chapter10
