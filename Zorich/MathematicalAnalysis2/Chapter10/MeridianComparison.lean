import Zorich.MathematicalAnalysis2.Chapter10.MeridianFirstIntegral

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set

-- PDF 112:39–42. To compare areas globally, introduce an
-- auxiliary parameter t with 0 ≤ t ≤ T. The interpolating
-- function H satisfies H″ = H and joins the two given radii.
def radiusInterpolant (A B T t : ℝ) :=
  (A * Real.sinh (T - t) + B * Real.sinh t) / Real.sinh T

def radiusRate (A B T t : ℝ) :=
  (B * Real.cosh t - A * Real.cosh (T - t)) / Real.sinh T

variable {a b A B T : ℝ}

theorem interpolantEnds (duration : 0 < T) :
    radiusInterpolant A B T 0 = A ∧ radiusInterpolant A B T T = B := by
  simp [radiusInterpolant, (Real.sinh_pos_iff.mpr duration).ne']

theorem interpolantPositive (left : 0 < A) (right : 0 < B) (duration : 0 < T)
    {t : ℝ} (member : t ∈ Icc 0 T) : 0 < radiusInterpolant A B T t := by
  rcases member.1.eq_or_lt with zero | positive
  · rw [← zero, (interpolantEnds duration).1]
    exact left
  have first := Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr member.2)
  have last := Real.sinh_pos_iff.mpr positive
  exact div_pos (add_pos_of_nonneg_of_pos (mul_nonneg left.le first) (mul_pos right last))
    (Real.sinh_pos_iff.mpr duration)

theorem interpolantDerivatives (A B T t : ℝ) :
    HasDerivAt (radiusInterpolant A B T) (radiusRate A B T t) t ∧
    HasDerivAt (radiusRate A B T) (radiusInterpolant A B T t) t := by
  have back := (hasDerivAt_id' t).const_sub T
  constructor
  · have first := ((back.sinh.const_mul A).add
      ((Real.hasDerivAt_sinh t).const_mul B)).div_const (Real.sinh T)
    convert first using 1 <;> try rfl
    unfold radiusRate
    ring
  have second := (((Real.hasDerivAt_cosh t).const_mul B).sub
    (back.cosh.const_mul A)).div_const (Real.sinh T)
  convert second using 1 <;> try rfl
  unfold radiusInterpolant
  ring

-- The comparison function is c(x−a) + H′(t)(f−H(t)/2) − c²t/2,
-- where c = (b−a)/T. Its total increment depends only on T and
-- the boundary data, even though t(x) need not be linear.
def meridianEnergy (a b A B T : ℝ) :=
  ((b - a) ^ 2 / T + B * radiusRate A B T T - A * radiusRate A B T 0) / 2

def areaComparison (A B T c : ℝ) (t f : ℝ → ℝ) (x : ℝ) :=
  c * x + radiusRate A B T (t x) * (f x - radiusInterpolant A B T (t x) / 2) -
    c ^ 2 * t x / 2

def areaComparisonRate (c H V f v q : ℝ) :=
  c + H * q * f + V * v - (H ^ 2 + V ^ 2 + c ^ 2) * q / 2

theorem comparisonDerivative (A B T c : ℝ) {t f : ℝ → ℝ} {x v q : ℝ}
    (time : HasDerivWithinAt t q (Icc a b) x)
    (slope : HasDerivWithinAt f v (Icc a b) x) :
    HasDerivWithinAt (areaComparison A B T c t f)
      (areaComparisonRate c (radiusInterpolant A B T (t x))
        (radiusRate A B T (t x)) (f x) v q) (Icc a b) x := by
  obtain ⟨first, second⟩ := interpolantDerivatives A B T (t x)
  have height := first.comp_hasDerivWithinAt x time
  have velocity := second.comp_hasDerivWithinAt x time
  have derivative := (((hasDerivWithinAt_id x (Icc a b)).const_mul c).add
    (velocity.mul (slope.sub (height.div_const 2)))).sub ((time.const_mul (c ^ 2)).div_const 2)
  convert derivative using 1 <;> try rfl
  simp only [areaComparisonRate, Pi.sub_apply, Function.comp_apply]
  ring

theorem comparisonIncrement (duration : 0 < T) {t f : ℝ → ℝ}
    (start : t a = 0) (finish : t b = T) (left : f a = A) (right : f b = B) :
    let P := areaComparison A B T ((b - a) / T) t f
    P b - P a = meridianEnergy a b A B T := by
  simp only [areaComparison, start, finish, left, right, (interpolantEnds duration).1,
    (interpolantEnds duration).2, meridianEnergy]
  field_simp
  ring

-- For t′ = √(1+v²)/f the energy majorant for area is exact.
-- Three squared differences show that the comparison derivative
-- then bounds the area density from below.
theorem comparisonLower (c H V f v : ℝ) (positive : 0 < f) :
    areaComparisonRate c H V f v (graphSpeed v / f) ≤ f * graphSpeed v := by
  let q := graphSpeed v / f
  have pos : 0 < q := div_pos (graphSpeed_positive _) positive
  have square : graphSpeed v ^ 2 = 1 + v ^ 2 := Real.sq_sqrt (by positivity)
  have relation : f * q = graphSpeed v := mul_div_cancel₀ _ positive.ne'
  have identity : (f * graphSpeed v - areaComparisonRate c H V f v q) * (2 * q) =
      (q * (f - H)) ^ 2 + (v - q * V) ^ 2 + (1 - q * c) ^ 2 := by
    unfold areaComparisonRate
    linear_combination square - (f * q - graphSpeed v) * relation
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (mul_pos (by norm_num : (0 : ℝ) < 2) pos)
  rw [identity]
  positivity

theorem comparisonUpper (c f V : ℝ) (positive : 0 < c) :
    f * graphSpeed (V * (1 / c)) ≤ areaComparisonRate c f V f (V * (1 / c)) (1 / c) := by
  let s := graphSpeed (V * (1 / c))
  have square : s ^ 2 = 1 + (V * (1 / c)) ^ 2 := Real.sq_sqrt (by positivity)
  have identity : (areaComparisonRate c f V f (V * (1 / c)) (1 / c) - f * s) *
      (2 * c) = (f - c * s) ^ 2 := by
    unfold areaComparisonRate
    rw [sub_sq, mul_pow, square]
    field_simp
    ring
  apply sub_nonneg.mp
  exact nonneg_of_mul_nonneg_left (identity.symm ▸ sq_nonneg _) (by positivity : 0 < 2 * c)

end
end Zorich.MathematicalAnalysis2.Chapter10
