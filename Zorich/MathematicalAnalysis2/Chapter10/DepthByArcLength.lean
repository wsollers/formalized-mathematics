import Zorich.MathematicalAnalysis2.Chapter10.DescentArcElement
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set

variable {x₁ : ℝ}

-- PDF 110:21–25. In (10.84) the increment of arc length
-- dominates the increment of depth. Thus s is a valid parameter
-- and the inverse x(s) cannot expand distances.
def arcInterval (f : differentiableCurves 0 x₁) : Set ℝ :=
  Icc 0 (descentArc f x₁)

def depthByArc (f : differentiableCurves 0 x₁) : ℝ → ℝ :=
  Function.invFunOn (descentArc f) (Icc 0 x₁)

theorem descentArcContinuous (f : differentiableCurves 0 x₁) :
    ContinuousOn (descentArc f) (Icc 0 x₁) :=
  fun _ inside => (descentArcDerivative f inside).continuousWithinAt

theorem descentArcDominates (f : differentiableCurves 0 x₁) :
    MonotoneOn (fun x => descentArc f x - x) (Icc 0 x₁) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg
    (f' := fun x => graphSpeed (curveIntegrand f.val.2 x) - 1) (convex_Icc _ _)
    ((descentArcContinuous f).sub continuousOn_id) ?_ ?_
  · intro x member
    exact ((descentArcDerivative f (interior_subset member)).sub
      (hasDerivWithinAt_id x _)).mono interior_subset
  intro x _
  apply sub_nonneg.mpr
  rw [graphSpeed, Real.le_sqrt (by norm_num) (by positivity)]
  nlinarith [sq_nonneg (curveIntegrand f.val.2 x)]

theorem descentArcStrict (f : differentiableCurves 0 x₁) :
    StrictMonoOn (descentArc f) (Icc 0 x₁) := by
  intro x inside y member ordered
  have comparison := descentArcDominates f inside member ordered.le
  dsimp only at comparison
  linarith

theorem descentArcSurjective (ordered : 0 ≤ x₁) (f : differentiableCurves 0 x₁) :
    SurjOn (descentArc f) (Icc 0 x₁) (arcInterval f) := by
  have image := (descentArcContinuous f).image_Icc_of_monotoneOn ordered
    (descentArcStrict f).monotoneOn
  have start : descentArc f 0 = 0 := intervalIntegral.integral_same
  rw [start] at image
  exact image.ge

theorem depthByArcLeft (f : differentiableCurves 0 x₁) {x : ℝ} (inside : x ∈ Icc 0 x₁) :
    depthByArc f (descentArc f x) = x :=
  (descentArcStrict f).injOn.leftInvOn_invFunOn inside

theorem depthByArcContinuous (ordered : 0 ≤ x₁) (f : differentiableCurves 0 x₁) :
    ContinuousOn (depthByArc f) (arcInterval f) := by
  have bound : LipschitzOnWith 1 (depthByArc f) (arcInterval f) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s first t second
    obtain ⟨x, left, rfl⟩ := descentArcSurjective ordered f first
    obtain ⟨y, right, rfl⟩ := descentArcSurjective ordered f second
    rw [depthByArcLeft f left, depthByArcLeft f right, Real.dist_eq, Real.dist_eq,
      NNReal.coe_one, one_mul]
    rcases le_total y x with order | order
    · have increase := (descentArcStrict f).monotoneOn right left order
      rw [abs_of_nonneg (sub_nonneg.mpr order), abs_of_nonneg (sub_nonneg.mpr increase)]
      linarith [descentArcDominates f right left order]
    have increase := (descentArcStrict f).monotoneOn left right order
    rw [abs_of_nonpos (sub_nonpos.mpr order), abs_of_nonpos (sub_nonpos.mpr increase)]
    linarith [descentArcDominates f left right order]
  exact bound.continuousOn

end
end Zorich.MathematicalAnalysis2.Chapter10
