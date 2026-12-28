import Zorich.MathematicalAnalysis2.Chapter10.GraphLengthRegularity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set MeasureTheory

variable {x₁ : ℝ}

-- PDF 109:45–48. As in (10.81), accumulate the arc length of
-- the graph from its initial point to the current depth x.
def descentArc (f : differentiableCurves 0 x₁) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, graphSpeed (curveIntegrand f.val.2 t)

theorem descentArcDerivative (f : differentiableCurves 0 x₁)
    {x : ℝ} (inside : x ∈ Icc 0 x₁) :
    HasDerivWithinAt (descentArc f) (graphSpeed (curveIntegrand f.val.2 x)) (Icc 0 x₁) x := by
  -- Extend the speed continuously at both ends before applying
  -- the fundamental theorem, then restrict back to the graph.
  have ordered := inside.1.trans inside.2
  let speed := fun t => graphSpeed (curveIntegrand f.val.2 t)
  let extension := IccExtend ordered ((Icc 0 x₁).restrict speed)
  have continuous : ContinuousOn speed (Icc 0 x₁) :=
    (continuousOn_const.add ((curveIntegrandContinuous f.val.2).pow 2)).sqrt
  have extended : Continuous extension :=
    continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_restrict.mp continuous)
  have agrees {t : ℝ} (member : t ∈ Icc 0 x₁) : extension t = speed t :=
    IccExtend_of_mem ordered _ member
  have slope := intervalIntegral.integral_hasDerivAt_right (extended.intervalIntegrable 0 x)
    extended.aestronglyMeasurable.stronglyMeasurableAtFilter extended.continuousAt
  rw [agrees inside] at slope
  apply slope.hasDerivWithinAt.congr_of_mem _ inside
  intro t member
  apply intervalIntegral.integral_congr
  intro u between
  rw [uIcc_of_le member.1] at between
  exact (agrees (Icc_subset_Icc_right member.2 between)).symm

-- For arbitrary signed dx, the length of the tangent displacement
-- uses |dx|. The descent follows the direction of increasing x.
theorem graphArcElement (slope dx : ℝ) :
    Real.sqrt (dx ^ 2 + (slope * dx) ^ 2) = graphSpeed slope * |dx| := by
  rw [show dx ^ 2 + (slope * dx) ^ 2 = (1 + slope ^ 2) * dx ^ 2 by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]
  rfl

theorem formula_10_84 (down : 0 < x₁) (f : differentiableCurves 0 x₁)
    {x dx : ℝ} (inside : x ∈ Icc 0 x₁) (forward : 0 ≤ dx) :
    let dy := derivWithin (curveIntegrand f.val.1) (Icc 0 x₁) x * dx
    let ds := derivWithin (descentArc f) (Icc 0 x₁) x * dx
    ds = Real.sqrt (dx ^ 2 + dy ^ 2) ∧
    Real.sqrt (dx ^ 2 + dy ^ 2) = Real.sqrt (1 + curveIntegrand f.val.2 x ^ 2) * dx := by
  have unique := uniqueDiffOn_Icc down x inside
  have slope : HasDerivWithinAt (curveIntegrand f.val.1) (curveIntegrand f.val.2 x)
      (Icc 0 x₁) x := by
    rw [curveIntegrandAt _ inside]
    exact f.property ⟨x, inside⟩
  dsimp only
  rw [slope.derivWithin unique, (descentArcDerivative f inside).derivWithin unique,
    graphArcElement, abs_of_nonneg forward]
  exact ⟨rfl, rfl⟩

abbrev ArcElementForDescent := @formula_10_84

end
end Zorich.MathematicalAnalysis2.Chapter10
