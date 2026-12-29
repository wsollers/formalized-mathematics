import Zorich.MathematicalAnalysis2.Chapter10.MeridianLowerBound
import Zorich.MathematicalAnalysis2.Chapter10.MeridianUpperBound

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set

variable {a b A B : ℝ} {g : differentiableCurves a b}

-- PDF 112:39–42. The shape of any minimizing regular meridian
-- is a catenary. Both boundary equations must hold.
theorem minimizingMeridianShape (ordered : a < b)
    (regular : g ∈ regularMeridians ordered.le A B)
    (minimum : IsMinOn revolutionArea (regularMeridians ordered.le A B) g) :
    ∃ c center : ℝ, 0 < c ∧
      A = c * Real.cosh ((a - center) / c) ∧
      B = c * Real.cosh ((b - center) / c) ∧
      ∀ x ∈ Icc a b,
        curveIntegrand g.val.1 x = c * Real.cosh ((x - center) / c) ∧
        curveIntegrand g.val.1 x / graphSpeed (curveIntegrand g.val.2 x) = c := by
  have radius (x : ℝ) (member : x ∈ Icc a b) : 0 < curveIntegrand g.val.1 x := by
    rw [curveIntegrandAt _ member]
    exact regular.2 _
  have slope (x : ℝ) (member : x ∈ Icc a b) :
      HasDerivWithinAt (curveIntegrand g.val.1) (curveIntegrand g.val.2 x) (Icc a b) x := by
    rw [curveIntegrandAt _ member]
    exact g.property ⟨x, member⟩
  have equation := meridianMomentumDerivative ordered regular minimum
  obtain ⟨c, scale, first⟩ := meridianFirstIntegral ordered radius slope equation
  obtain ⟨center, form⟩ := meridianCatenary scale first equation
  have left := left_mem_Icc.mpr ordered.le
  have right := right_mem_Icc.mpr ordered.le
  refine ⟨c, center, scale, ?_, ?_, fun x hx => ⟨(form x hx).1, first x hx⟩⟩
  · exact ((curveIntegrandAt g.val.1 left).trans regular.1.1).symm.trans (form a left).1
  exact ((curveIntegrandAt g.val.1 right).trans regular.1.2).symm.trans (form b right).1

-- No such minimizer exists for arbitrary prescribed circles.
-- The momentum has absolute value strictly below the radius,
-- whereas its derivative is at least one.
theorem noMeridianMinimumForWideGap (ordered : a < b) (gap : A + B ≤ b - a) :
    ¬ ∃ g ∈ regularMeridians ordered.le A B,
      IsMinOn revolutionArea (regularMeridians ordered.le A B) g := by
  rintro ⟨g, regular, minimum⟩
  let p := meridianMomentum (curveIntegrand g.val.1) (curveIntegrand g.val.2)
  let s := fun x => graphSpeed (curveIntegrand g.val.2 x)
  have derivative : ∀ x ∈ Icc a b, HasDerivWithinAt p (s x) (Icc a b) x :=
    meridianMomentumDerivative ordered regular minimum
  have bound (x : ℝ) (member : x ∈ Icc a b) : |p x| < curveIntegrand g.val.1 x := by
    have radius : 0 < curveIntegrand g.val.1 x := by
      rw [curveIntegrandAt _ member]
      exact regular.2 _
    unfold p meridianMomentum graphSpeedSlope
    rw [abs_mul, abs_of_pos radius, abs_div, abs_of_pos (graphSpeed_positive _)]
    apply mul_lt_of_lt_one_right radius
    rw [div_lt_one (graphSpeed_positive _), graphSpeed, Real.lt_sqrt (abs_nonneg _), sq_abs]
    linarith
  have left := bound a (left_mem_Icc.mpr ordered.le)
  have right := bound b (right_mem_Icc.mpr ordered.le)
  rw [curveIntegrandAt _ (left_mem_Icc.mpr ordered.le), regular.1.1] at left
  rw [curveIntegrandAt _ (right_mem_Icc.mpr ordered.le), regular.1.2] at right
  obtain ⟨x, _, value⟩ := exists_hasDerivAt_eq_slope p s ordered
    (fun t ht => (derivative t ht).continuousWithinAt)
    (fun t ht => (derivative t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  have speed : 1 ≤ s x := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  rw [value, le_div_iff₀ (sub_pos.mpr ordered)] at speed
  linarith [(abs_lt.mp left).1, (abs_lt.mp right).2]

-- A catenary in the parameter t = (x−a)/c is the unique
-- hyperbolic interpolant of its boundary values.
theorem catenaryAsInterpolant {α T t : ℝ} (duration : 0 < T) (c : ℝ) :
    radiusInterpolant (c * Real.cosh α) (c * Real.cosh (T + α)) T t =
      c * Real.cosh (t + α) := by
  rw [radiusInterpolant, div_eq_iff (Real.sinh_pos_iff.mpr duration).ne', Real.sinh_sub,
    Real.cosh_add, Real.cosh_add]
  ring

end
end Zorich.MathematicalAnalysis2.Chapter10
