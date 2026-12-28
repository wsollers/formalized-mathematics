import Zorich.MathematicalAnalysis2.Chapter10.StraightExtremal

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set MeasureTheory

-- PDF 108:38–47 and 109:24–25. Check the minimum directly
-- in the stated C¹ graph class. A nonzero slope anywhere makes
-- the continuous speed strictly greater than one there.
theorem unitGraphLengthMinimum {f : differentiableCurves 0 1}
    (fixed : f ∈ fixedEndpointCurves zero_le_one 0 0) :
    1 ≤ graphLength f ∧ (graphLength f = 1 ↔ f = 0) := by
  let speed := fun x => graphSpeed (curveIntegrand f.val.2 x)
  have length : graphLength f = ∫ x in (0 : ℝ)..1, speed x := (formula_10_81 f).2.1
  have continuous : ContinuousOn speed (Icc (0 : ℝ) 1) :=
    (continuousOn_const.add ((curveIntegrandContinuous f.val.2).pow 2)).sqrt
  have bound (x : ℝ) : 1 ≤ speed x :=
    Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have one : (∫ _ in (0 : ℝ)..1, (1 : ℝ)) = 1 := by
    norm_num [intervalIntegral.integral_const]
  rw [length]
  refine ⟨one.symm.le.trans (intervalIntegral.integral_mono_on zero_le_one
    intervalIntegrable_const (continuous.intervalIntegrable_of_Icc zero_le_one)
    (fun x _ => bound x)), ?_⟩
  constructor
  · intro minimum
    apply graphZeroOfConstantSlope fixed (c := 0)
    intro x inside
    by_contra nonzero
    have greater : 1 < speed x := by
      have positive := sq_pos_of_ne_zero nonzero
      exact Real.sqrt_one.symm.trans_lt
        (Real.sqrt_lt_sqrt zero_le_one (lt_add_of_pos_right 1 positive))
    have strict := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      zero_lt_one continuousOn_const continuous (fun t _ => bound t) ⟨x, inside, greater⟩
    exact strict.ne (one.trans minimum.symm)
  intro zero
  refine Eq.trans ?_ one
  apply intervalIntegral.integral_congr
  intro x inside
  rw [uIcc_of_le zero_le_one] at inside
  change graphSpeed (curveIntegrand f.val.2 x) = 1
  rw [curveIntegrandAt _ inside, zero]
  change graphSpeed 0 = 1
  norm_num [graphSpeed]

-- The smooth extremal found from (10.82) is the unique
-- shortest graph, namely x ↦ (x,0) on the unit segment.
theorem example_10_6_2 :
    (0 : differentiableCurves 0 1) ∈ fixedEndpointCurves zero_le_one 0 0 ∧
    (∀ x ∈ Icc (0 : ℝ) 1, planeGraph 0 x = WithLp.toLp 2 ![x, 0]) ∧
    graphLength 0 = 1 ∧
    ∀ f ∈ fixedEndpointCurves zero_le_one 0 0,
      (twiceContinuouslyDifferentiableCurve f →
        affineExtremum graphLength (fixedEndpointCurves zero_le_one 0 0) f → f = 0) ∧
      1 ≤ graphLength f ∧ (graphLength f = 1 ↔ f = 0) := by
  have fixed : (0 : differentiableCurves 0 1) ∈ fixedEndpointCurves zero_le_one 0 0 :=
    ⟨rfl, rfl⟩
  refine ⟨fixed, ?_, (unitGraphLengthMinimum fixed).2.mpr rfl, fun _ endpoints =>
    ⟨fun regular => straightExtremal regular endpoints, unitGraphLengthMinimum endpoints⟩⟩
  intro x inside
  rw [planeGraph, curveIntegrandAt _ inside]
  rfl

abbrev ShortestGraphBetweenFixedEndpoints := example_10_6_2

end
end Zorich.MathematicalAnalysis2.Chapter10
