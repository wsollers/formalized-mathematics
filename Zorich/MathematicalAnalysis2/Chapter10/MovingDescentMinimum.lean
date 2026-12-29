import Zorich.MathematicalAnalysis2.Chapter10.MovingDescentEquation

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set MeasureTheory

variable {g u b A B : ℝ} {f : differentiableCurves 0 b}

-- PDF 112:47–49. Check sufficiency in the graph class. The arc
-- element lies above its tangent line, strictly for a new slope.
theorem graphSpeedStrictSupport {p q : ℝ} (different : p ≠ q) :
    graphSpeed p + graphSpeedSlope p * (q - p) < graphSpeed q := by
  have first : graphSpeed p ^ 2 = 1 + p ^ 2 := Real.sq_sqrt (by positivity)
  have second : graphSpeed q ^ 2 = 1 + q ^ 2 := Real.sq_sqrt (by positivity)
  have positive := graphSpeed_positive p
  have square : (1 + p * q) ^ 2 < (graphSpeed p * graphSpeed q) ^ 2 := by
    rw [mul_pow, first, second]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr different)]
  have strict : 1 + p * q < graphSpeed p * graphSpeed q := by
    by_contra! reverse
    exact square.not_ge (pow_le_pow_left₀ (mul_pos positive (graphSpeed_positive q)).le reverse 2)
  rw [← mul_lt_mul_iff_right₀ positive, graphSpeedSlope, mul_add, ← mul_assoc,
    mul_div_cancel₀ _ positive.ne', ← sq]
  nlinarith

-- Each admissible slope integrates to the same displacement.
private theorem horizontalDisplacement (ordered : 0 < b)
    (fixed : f ∈ fixedEndpointCurves ordered.le A B) :
    (∫ x in (0 : ℝ)..b, curveIntegrand f.val.2 x) = B - A := by
  have slope (x : ℝ) (member : x ∈ Ioo 0 b) :
      HasDerivAt (curveIntegrand f.val.1) (curveIntegrand f.val.2 x) x := by
    have inside := Ioo_subset_Icc_self member
    rw [curveIntegrandAt _ inside]
    exact (f.property ⟨x, inside⟩).hasDerivAt (Icc_mem_nhds member.1 member.2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ordered.le
    (curveIntegrandContinuous f.val.1) slope
    ((curveIntegrandContinuous f.val.2).intervalIntegrable_of_Icc ordered.le),
    curveIntegrandAt _ (right_mem_Icc.mpr ordered.le), fixed.2,
    curveIntegrandAt _ (left_mem_Icc.mpr ordered.le), fixed.1]

private theorem slopesDiffer (ordered : 0 < b)
    (fixed : f ∈ fixedEndpointCurves ordered.le A B)
    {k : differentiableCurves 0 b} (admissible : k ∈ fixedEndpointCurves ordered.le A B)
    (different : k ≠ f) :
    ∃ x ∈ Icc 0 b, curveIntegrand f.val.2 x ≠ curveIntegrand k.val.2 x := by
  by_contra! equal
  apply different
  apply differentiableCurves_ext ordered
  apply ContinuousMap.ext
  intro x
  let difference := fun t => curveIntegrand k.val.1 t - curveIntegrand f.val.1 t
  have rate (t : ℝ) (inside : t ∈ Icc 0 b) : HasDerivWithinAt difference 0 (Icc 0 b) t := by
    have derivative := (k.property ⟨t, inside⟩).sub (f.property ⟨t, inside⟩)
    have same := equal t inside
    rw [curveIntegrandAt _ inside, curveIntegrandAt _ inside] at same
    rw [same, sub_self] at derivative
    exact derivative
  have continuous : ContinuousOn difference (Icc 0 b) :=
    (curveIntegrandContinuous _).sub (curveIntegrandContinuous _)
  have initial : difference 0 = 0 := by
    simp only [difference, curveIntegrandAt _ (left_mem_Icc.mpr ordered.le),
      admissible.1, fixed.1, sub_self]
  have flat := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f' := fun _ => (0 : ℝ)) x.property.1 (continuous.mono (Icc_subset_Icc_right x.property.2))
    (fun t ht => (rate t ⟨ht.1.le, ht.2.le.trans x.property.2⟩).hasDerivAt
      (Icc_mem_nhds ht.1 (ht.2.trans_le x.property.2))) intervalIntegrable_const
  rw [intervalIntegral.integral_zero, initial, sub_zero] at flat
  have same : curveIntegrand k.val.1 x = curveIntegrand f.val.1 x := sub_eq_zero.mp flat.symm
  rwa [curveIntegrandAt _ x.property, curveIntegrandAt _ x.property] at same

-- The constant velocity partial multiplies the difference of
-- the two displacements. This integrates to zero.
theorem movingTimeStrictMinimum (gravity : 0 < g) (moving : 0 < u) (ordered : 0 < b)
    (fixed : f ∈ fixedEndpointCurves ordered.le A B)
    {c : ℝ} (equation : ∀ x ∈ Icc 0 b,
      movingTimeWeight g u x * graphSpeedSlope (curveIntegrand f.val.2 x) = c)
    {k : differentiableCurves 0 b} (admissible : k ∈ fixedEndpointCurves ordered.le A B)
    (different : k ≠ f) : movingTravelTime g u f < movingTravelTime g u k := by
  let p := curveIntegrand f.val.2
  let q := curveIntegrand k.val.2
  let W := movingTimeWeight g u
  let D := fun x => c * (q x - p x)
  have integrand (h : ScalarCurve ℝ 0 b) :
      ContinuousOn (fun x => W x * graphSpeed (curveIntegrand h x)) (Icc 0 b) :=
    (movingWeightContinuous gravity moving _).mul
      (continuousOn_const.add ((curveIntegrandContinuous h).pow 2)).sqrt
  have variation : ContinuousOn D (Icc 0 b) :=
    continuousOn_const.mul ((curveIntegrandContinuous _).sub (curveIntegrandContinuous _))
  have zero : (∫ x in (0 : ℝ)..b, D x) = 0 := by
    unfold D q p
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      ((curveIntegrandContinuous k.val.2).intervalIntegrable_of_Icc ordered.le)
      ((curveIntegrandContinuous f.val.2).intervalIntegrable_of_Icc ordered.le),
      horizontalDisplacement ordered fixed, horizontalDisplacement ordered admissible,
      sub_self, mul_zero]
  have strict (x : ℝ) (inside : x ∈ Icc 0 b) (changed : p x ≠ q x) :
      W x * graphSpeed (p x) + D x < W x * graphSpeed (q x) := by
    have depth := inside.1
    have positive : 0 < W x := by unfold W movingTimeWeight; positivity
    unfold D
    rw [← equation x inside, mul_assoc, ← mul_add]
    exact mul_lt_mul_of_pos_left (graphSpeedStrictSupport changed) positive
  obtain ⟨z, inside, changed⟩ := slopesDiffer ordered fixed admissible different
  have bound := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    ordered ((integrand f.val.2).add variation) (integrand k.val.2)
    (fun x hx => by
      change W x * graphSpeed (p x) + D x ≤ W x * graphSpeed (q x)
      by_cases same : p x = q x
      · simp only [D, same, sub_self, mul_zero, add_zero, le_refl]
      exact (strict x (Ioc_subset_Icc_self hx) same).le)
    ⟨z, inside, strict z inside changed⟩
  simp only [Pi.add_apply] at bound
  rw [intervalIntegral.integral_add ((integrand f.val.2).intervalIntegrable_of_Icc ordered.le)
    (variation.intervalIntegrable_of_Icc ordered.le), zero, add_zero] at bound
  exact bound

end
end Zorich.MathematicalAnalysis2.Chapter10
