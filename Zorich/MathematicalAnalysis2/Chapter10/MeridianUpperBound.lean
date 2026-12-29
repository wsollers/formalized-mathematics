import Zorich.MathematicalAnalysis2.Chapter10.MeridianComparison

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set MeasureTheory

variable {a b A B T : ℝ}

-- PDF 112:39–42. For every T > 0 the linear parameter
-- x = a + ct gives a competitor whose area is bounded above by
-- 2π times the energy of the corresponding interpolant.
theorem meridianAreaCompetitor (ordered : a < b) (left : 0 < A) (right : 0 < B)
    (duration : 0 < T) :
    ∃ g ∈ regularMeridians ordered.le A B,
      (∀ x : Icc a b, g.val.1 x = radiusInterpolant A B T ((x.val - a) / ((b - a) / T))) ∧
      formula_10_71 a b meridianIntegrand g ≤ meridianEnergy a b A B T := by
  let c := (b - a) / T
  have positive : 0 < c := div_pos (sub_pos.mpr ordered) duration
  let t := fun x => (x - a) / c
  have start : t a = 0 := by simp [t]
  have finish : t b = T := by
    change (b - a) / c = T
    rw [div_eq_iff positive.ne', mul_comm]
    exact (div_mul_cancel₀ _ duration.ne').symm
  have time (x : ℝ) : HasDerivAt t (1 / c) x := ((hasDerivAt_id' x).sub_const a).div_const c
  let f := radiusInterpolant A B T ∘ t
  let v := fun x => radiusRate A B T (t x) * (1 / c)
  have slope (x : ℝ) : HasDerivAt f (v x) x :=
    (interpolantDerivatives A B T (t x)).1.comp x (time x)
  have continuous : Continuous v := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (((interpolantDerivatives A B T (t x)).2.comp x (time x)).mul_const
      (1 / c)).continuousAt
  have height : Continuous f := continuous_iff_continuousAt.mpr fun x => (slope x).continuousAt
  let F : ScalarCurve ℝ a b := ⟨fun x => f x, height.comp continuous_subtype_val⟩
  let V : ScalarCurve ℝ a b := ⟨fun x => v x, continuous.comp continuous_subtype_val⟩
  have curve : (F,V) ∈ differentiableCurves a b := fun x =>
    (slope x).hasDerivWithinAt.congr_of_mem (fun _ member => curveIntegrandAt F member) x.property
  let g : differentiableCurves a b := ⟨(F,V), curve⟩
  have first : f a = A := by
    simp only [f, Function.comp_apply, start, (interpolantEnds duration).1]
  have last : f b = B := by
    simp only [f, Function.comp_apply, finish, (interpolantEnds duration).2]
  refine ⟨g, ⟨⟨first, last⟩, ?_⟩, fun _ => rfl, ?_⟩
  · intro x
    have member : t x ∈ Icc 0 T := by
      have lower := div_nonneg (sub_nonneg.mpr x.property.1) positive.le
      have upper := div_le_div_of_nonneg_right (sub_le_sub x.property.2 (le_refl a)) positive.le
      exact ⟨lower, upper.trans_eq finish⟩
    exact interpolantPositive left right duration member
  let P := areaComparison A B T c t f
  let D := fun x => areaComparisonRate c (f x) (radiusRate A B T (t x)) (f x) (v x) (1 / c)
  have derivative (x : ℝ) : HasDerivWithinAt P (D x) (Icc a b) x :=
    comparisonDerivative A B T c (time x).hasDerivWithinAt (slope x).hasDerivWithinAt
  have increment : P b - P a = meridianEnergy a b A B T :=
    comparisonIncrement duration start finish first last
  rw [← increment]
  have integrable := ((lagrangianContinuous meridianIntegrandRegular).comp_continuousOn
    (trajectoryContinuous g)).integrableOn_Icc (μ := volume)
  apply intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (g' := D) ordered.le
    (fun x _ => (derivative x).continuousWithinAt) _ integrable
  · intro x inside
    have member := Ioo_subset_Icc_self inside
    change curveIntegrand F x * graphSpeed (curveIntegrand V x) ≤ _
    rw [curveIntegrandAt _ member, curveIntegrandAt _ member]
    exact comparisonUpper c (f x) (radiusRate A B T (t x)) positive
  exact fun x hx => ((derivative x).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt

end
end Zorich.MathematicalAnalysis2.Chapter10
