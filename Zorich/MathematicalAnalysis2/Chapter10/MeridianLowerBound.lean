import Zorich.MathematicalAnalysis2.Chapter10.MeridianComparison

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set MeasureTheory

variable {a b A B T : ℝ}

-- PDF 112:39–42. Use the parameter satisfying f dt = ds.
-- It is strictly increasing because ds/dx = √(1+f′²).
theorem meridianAreaLowerBound (ordered : a < b) {g : differentiableCurves a b}
    (regular : g ∈ regularMeridians ordered.le A B) :
    ∃ T : ℝ, 0 < T ∧ meridianEnergy a b A B T ≤ formula_10_71 a b meridianIntegrand g ∧
      ∃ t : ℝ → ℝ, t a = 0 ∧ t b = T ∧ ∀ x ∈ Icc a b,
        HasDerivAt t (graphSpeed (curveIntegrand g.val.2 x) / curveIntegrand g.val.1 x) x := by
  let f := curveIntegrand g.val.1
  let v := curveIntegrand g.val.2
  let q := fun x => graphSpeed (v x) / f x
  have radius (x : ℝ) (member : x ∈ Icc a b) : 0 < f x := by
    rw [show f x = _ from curveIntegrandAt g.val.1 member]
    exact regular.2 _
  have positive (x : ℝ) (member : x ∈ Icc a b) : 0 < q x :=
    div_pos (graphSpeed_positive _) (radius x member)
  have speedContinuous : Continuous graphSpeed :=
    continuous_iff_continuousAt.mpr fun u => (graphSpeed_derivative u).continuousAt
  have continuous : ContinuousOn q (Icc a b) :=
    (speedContinuous.comp_continuousOn (curveIntegrandContinuous _)).div
      (curveIntegrandContinuous _) (fun x hx => (radius x hx).ne')
  obtain ⟨_, u, _, _, _, primitive, rate⟩ := endpointTestFunction ordered continuous
  let t := fun x => u x - u a
  let T := t b
  have time (x : ℝ) (member : x ∈ Icc a b) : HasDerivAt t (q x) x :=
    (rate x member).sub_const _
  have start : t a = 0 := sub_self _
  have duration : 0 < T := by
    obtain ⟨x, inside, equal⟩ := exists_hasDerivAt_eq_slope t q ordered
      (primitive.sub continuous_const).continuousOn (fun x hx => time x (Ioo_subset_Icc_self hx))
    rw [start, sub_zero] at equal
    change 0 < t b
    rw [← (eq_div_iff (sub_pos.mpr ordered).ne').mp equal]
    exact mul_pos (positive x (Ioo_subset_Icc_self inside)) (sub_pos.mpr ordered)
  refine ⟨T, duration, ?_, t, start, rfl, time⟩
  let c := (b - a) / T
  let P := areaComparison A B T c t f
  let D := fun x => areaComparisonRate c (radiusInterpolant A B T (t x))
    (radiusRate A B T (t x)) (f x) (v x) (q x)
  have derivative (x : ℝ) (member : x ∈ Icc a b) : HasDerivWithinAt P (D x) (Icc a b) x := by
    have slope : HasDerivWithinAt f (v x) (Icc a b) x := by
      rw [show v x = _ from curveIntegrandAt g.val.2 member]
      exact g.property ⟨x, member⟩
    exact comparisonDerivative A B T c (time x member).hasDerivWithinAt slope
  have left : f a = A := (curveIntegrandAt g.val.1 (left_mem_Icc.mpr ordered.le)).trans regular.1.1
  have right : f b = B := (curveIntegrandAt g.val.1 (right_mem_Icc.mpr ordered.le)).trans regular.1.2
  have increment : P b - P a = meridianEnergy a b A B T :=
    comparisonIncrement duration start rfl left right
  rw [← increment]
  have integrable := ((lagrangianContinuous meridianIntegrandRegular).comp_continuousOn
    (trajectoryContinuous g)).integrableOn_Icc (μ := volume)
  apply intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g' := D) ordered.le
    (fun x hx => (derivative x hx).continuousWithinAt) _ integrable
  · exact fun x hx => comparisonLower _ _ _ _ _ (radius x (Ioo_subset_Icc_self hx))
  exact fun x hx => ((derivative x (Ioo_subset_Icc_self hx)).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt

end
end Zorich.MathematicalAnalysis2.Chapter10
