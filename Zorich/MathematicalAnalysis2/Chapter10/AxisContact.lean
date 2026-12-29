import Zorich.MathematicalAnalysis2.Chapter10.MeridianDiskComparison

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set MeasureTheory

variable {a b A B : ℝ} {g : differentiableCurves a b}

-- Even if contact with the axis is allowed in the comparison
-- class, no minimizer touches it. Split the area at the point
-- of contact and use √(1+v²) > |v| on both subintervals.
def nonnegativeMeridians (ordered : a ≤ b) (A B : ℝ) : Set (differentiableCurves a b) :=
  {g | g ∈ fixedEndpointCurves ordered A B ∧ ∀ x : Icc a b, 0 ≤ g.val.1 x}

theorem diskAreaLessOfAxisContact (ordered : a < b) (left : 0 < A) (right : 0 < B)
    (admissible : g ∈ nonnegativeMeridians ordered.le A B)
    {z : Icc a b} (contact : g.val.1 z = 0) :
    (A ^ 2 + B ^ 2) / 2 < formula_10_71 a b meridianIntegrand g := by
  let f := curveIntegrand g.val.1
  let v := curveIntegrand g.val.2
  let p := fun x => f x * v x
  let density := fun x => f x * graphSpeed (v x)
  have first : f a = A := (curveIntegrandAt g.val.1 (left_mem_Icc.mpr ordered.le)).trans
    admissible.1.1
  have last : f b = B := (curveIntegrandAt g.val.1 (right_mem_Icc.mpr ordered.le)).trans
    admissible.1.2
  have zero : f z = 0 := (curveIntegrandAt g.val.1 z.property).trans contact
  have before : a < z.val := z.property.1.lt_of_ne fun equal => by
    rw [equal, zero] at first
    exact left.ne first
  have after : z.val < b := z.property.2.lt_of_ne fun equal => by
    rw [← equal, zero] at last
    exact right.ne last
  have nonneg (x : ℝ) (member : x ∈ Icc a b) : 0 ≤ f x := by
    rw [show f x = _ from curveIntegrandAt g.val.1 member]
    exact admissible.2 _
  have speed (x : ℝ) : -v x < graphSpeed (v x) ∧ v x < graphSpeed (v x) := by
    have strict : |v x| < graphSpeed (v x) := by
      rw [graphSpeed, Real.lt_sqrt (abs_nonneg _), sq_abs]
      linarith
    exact ⟨(neg_le_abs _).trans_lt strict, (le_abs_self _).trans_lt strict⟩
  have continuous : ContinuousOn p (Icc a b) :=
    (curveIntegrandContinuous g.val.1).mul (curveIntegrandContinuous g.val.2)
  have area : ContinuousOn density (Icc a b) :=
    (lagrangianContinuous meridianIntegrandRegular).comp_continuousOn (trajectoryContinuous g)
  have primitive {u w : ℝ} (increasing : u < w) (inside : Icc u w ⊆ Icc a b) :
      (∫ x in u..w, p x) = f w ^ 2 / 2 - f u ^ 2 / 2 := by
    have derivative (x : ℝ) (member : x ∈ Ioo u w) :
        HasDerivAt (fun y => f y ^ 2 / 2) (p x) x := by
      have inner := inside (Ioo_subset_Icc_self member)
      have slope : HasDerivAt f (v x) x := by
        rw [show v x = _ from curveIntegrandAt g.val.2 inner]
        exact ((g.property ⟨x, inner⟩).mono inside).hasDerivAt (Icc_mem_nhds member.1 member.2)
      have derivative := (slope.mul slope).div_const (2 : ℝ)
      rw [mul_comm (v x), ← two_mul, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
        at derivative
      simp only [sq]
      exact derivative
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le increasing.le
      (((curveIntegrandContinuous g.val.1).mono inside).pow 2 |>.div_const 2) derivative
      ((continuous.mono inside).intervalIntegrable_of_Icc increasing.le)
  have initial : Icc a z.val ⊆ Icc a b := Icc_subset_Icc_right after.le
  have final : Icc z.val b ⊆ Icc a b := Icc_subset_Icc_left before.le
  have lower := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    before (continuous.neg.mono initial) (area.mono initial)
    (fun x hx => by
      change -(f x * v x) ≤ f x * graphSpeed (v x)
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (speed x).1.le (nonneg x (initial (Ioc_subset_Icc_self hx))))
    ⟨a, left_mem_Icc.mpr before.le, by
      change -(f a * v a) < f a * graphSpeed (v a)
      rw [← mul_neg, first]
      exact mul_lt_mul_of_pos_left (speed a).1 left⟩
  have upper := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    after (continuous.mono final) (area.mono final)
    (fun x hx => mul_le_mul_of_nonneg_left (speed x).2.le
      (nonneg x (final (Ioc_subset_Icc_self hx))))
    ⟨b, right_mem_Icc.mpr after.le, mul_lt_mul_of_pos_left (speed b).2 (last.symm ▸ right)⟩
  change (∫ x in a..z.val, -p x) < _ at lower
  rw [intervalIntegral.integral_neg, primitive before initial, zero, first] at lower
  rw [primitive after final, zero, last] at upper
  have total := add_lt_add lower upper
  rw [intervalIntegral.integral_add_adjacent_intervals
    ((area.mono initial).intervalIntegrable_of_Icc before.le)
    ((area.mono final).intervalIntegrable_of_Icc after.le)] at total
  change _ < ∫ x in a..b, density x
  linarith

end
end Zorich.MathematicalAnalysis2.Chapter10
