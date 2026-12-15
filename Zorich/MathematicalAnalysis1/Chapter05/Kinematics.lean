import Zorich.MathematicalAnalysis1.Chapter05.FirstExamples

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Real Filter Topology Set Asymptotics

-- 209:100-210:7 exercise EllipticTangent | At (a cos t,b sin t) the tangent determinant equation gives the requested form, including vertical tangents.
theorem exercise_5_1_1_a (a b t X Y : ℝ) (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun s => (a*cos s,b*sin s)) (-a*sin t,b*cos t) t ∧
    ((X-a*cos t)*(b*cos t) - (Y-b*sin t)*(-a*sin t) = 0 ↔
      X*(a*cos t)/a^2 + Y*(b*sin t)/b^2 = 1) := by
  constructor
  · simpa using ((hasDerivAt_cos t).const_mul a).prodMk ((hasDerivAt_sin t).const_mul b)
  have e : (X-a*cos t)*(b*cos t) - (Y-b*sin t)*(-a*sin t) = X*cos t*b + Y*sin t*a - a*b := by
    linear_combination -a*b * sin_sq_add_cos_sq t
  rw [e, show X*(a*cos t)/a^2 = X*cos t/a by field_simp <;> ring,
    show Y*(b*sin t)/b^2 = Y*sin t/b by field_simp <;> ring]
  field_simp
  constructor <;> intro h <;> linarith

-- 210:8-14 exercise EllipticReflection | Focal distances a±c cos t; the unit directions toward the foci have opposite tangent projections.
theorem exercise_5_1_1_b (a b t : ℝ) (hb : 0 < b) (h : b < a) :
    let c := √(a^2-b^2)
    ∀ z : ℝ, z = c ∨ z = -c →
      0 < a-z*cos t ∧ (z-a*cos t)^2+(b*sin t)^2 = (a-z*cos t)^2 ∧
      ((z-a*cos t)*(-a*sin t)-b*sin t*(b*cos t))/(a-z*cos t) = -z*sin t := by
  intro c z hz
  have hz2 : z^2 = a^2-b^2 := by
    rcases hz with rfl|rfl <;> simp [c,Real.sq_sqrt (by nlinarith : 0 ≤ a^2-b^2)]
  have hp : 0 < a-z*cos t := by
    have k := mul_le_of_le_one_right (abs_nonneg z) (abs_cos_le_one t)
    rw [← abs_mul] at k
    nlinarith [le_abs_self (z*cos t),sq_abs z]
  refine ⟨hp,?_,(div_eq_iff hp.ne').mpr ?_⟩
  · linear_combination sin t^2 * hz2 + (a^2-z^2) * sin_sq_add_cos_sq t
  linear_combination -sin t*cos t * hz2

-- 210:15-17 exercise SineRadians | First-order sine formula at π/6 in radians.
theorem exercise_5_1_2_a :
    (fun h => sin (π/6+h)-1/2-h*(√3/2)) =o[𝓝 0] (fun h => h) := by
  simpa [sin_pi_div_six,cos_pi_div_six] using
    hasDerivAt_iff_isLittleO_nhds_zero.mp (hasDerivAt_sin (π/6))

-- 210:18-18 exercise SineDegrees | The step in degrees contributes π/180.
theorem exercise_5_1_2_b : HasDerivAt (fun h => sin ((30+h)*(π/180))) (√3/2*(π/180)) 0 ∧
    sin ((30:ℝ)*(π/180)) = 1/2 := by
  have u := (((hasDerivAt_id' (0:ℝ)).const_add 30).mul_const (π/180)).sin
  simpa [show (30:ℝ)*(π/180) = π/6 by ring,cos_pi_div_six,sin_pi_div_six] using And.intro u sin_pi_div_six

-- 210:19-20 exercise CosineRadians | First-order cosine formula at π/4 in radians.
theorem exercise_5_1_2_c :
    (fun h => cos (π/4+h)-√2/2-h*(-(√2/2))) =o[𝓝 0] (fun h => h) := by
  simpa [sin_pi_div_four,cos_pi_div_four] using
    hasDerivAt_iff_isLittleO_nhds_zero.mp (hasDerivAt_cos (π/4))

-- 210:21-21 exercise CosineDegrees | Cosine at 45 degrees with the angular conversion.
theorem exercise_5_1_2_d : HasDerivAt (fun h => cos ((45+h)*(π/180))) (-(√2/2)*(π/180)) 0 ∧
    cos ((45:ℝ)*(π/180)) = √2/2 := by
  have u := (((hasDerivAt_id' (0:ℝ)).const_add 45).mul_const (π/180)).cos
  simpa [show (45:ℝ)*(π/180) = π/4 by ring,cos_pi_div_four,sin_pi_div_four] using And.intro u cos_pi_div_four

-- 210:22-27 exercise RotatingWater | Resolve gravity and normal pressure per unit mass against the centripetal acceleration.
theorem exercise_5_1_3_a {ω x g p d : ℝ} (hg : 0 < g)
    (radial : -p*d = -ω^2*x) (vertical : p-g = 0) : d = ω^2/g*x := by
  have e : p = g := sub_eq_zero.mp vertical
  subst p
  field_simp
  linarith [radial]

-- 210:28-29 exercise WaterProfile | The arbitrary height is independent of the slope condition.
theorem exercise_5_1_3_b (ω g c x : ℝ) (hg : 0 < g) :
    HasDerivAt (fun u => c + ω^2/(2*g)*u^2) (ω^2/g*x) x := by
  have h := (((hasDerivAt_id' x).pow 2).const_mul (ω^2/(2*g))).const_add c
  convert! h using 1 <;> norm_num <;> ring

-- 210:30-31 exercise OffsetAxis | For a parallel displaced axis only the signed distance changes; glass geometry does not enter.
theorem exercise_5_1_3_c {ω x g p d a : ℝ} (hg : 0 < g)
    (hr : -p*d = -ω^2*(x-a)) (hv : p-g = 0) : d = ω^2/g*(x-a) :=
  exercise_5_1_3_a hg hr hv

-- 210:32-35 exercise SlidingComponents | For a smooth frictionless constraint the curvature contribution q is needed besides the slope p.
theorem exercise_5_1_4_a {p q g X Y : ℝ} (tangent : X+p*Y = -g*p)
    (normal : Y-p*X = q) : X = -p*(g+q)/(1+p^2) ∧ Y = (q-g*p^2)/(1+p^2) := by
  have h : 0 < 1+p^2 := by positivity
  constructor <;> apply (eq_div_iff h.ne').mpr
  · linear_combination tangent - p*normal
  linear_combination p*tangent + normal

-- 210:36-38 exercise HorizontalPeak | Release at height H: energy and normal acceleration give a peak magnitude at |x|=1/√12.
theorem exercise_5_1_4_b {H x v X Y g : ℝ} (hg : 0 < g) (hH : 1/12 ≤ H)
    (energy : v^2*(1+4*x^2) = 2*g*(H-x^2))
    (ht : X+2*x*Y = -g*(2*x)) (hn : Y-2*x*X = 2*v^2) :
    let A := fun u : ℝ => 2*u*g*(1+4*H)/(1+4*u^2)^2
    X = -A x ∧ (1/√12)^2 ≤ H ∧ |A x| ≤ A (1/√12) := by
  intro A
  have k : (√12)^2 = 12 := Real.sq_sqrt (by norm_num)
  have r : 0 < √12 := by positivity
  have b : (1/√12)^2 = 1/12 := by rw [div_pow,k,one_pow]
  refine ⟨?_,b.le.trans hH,?_⟩
  · rw [(exercise_5_1_4_a ht hn).1]
    unfold A
    rw [show (2*x)^2 = 4*x^2 by ring]
    rw [← neg_div, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination -4*x*(1+4*x^2)*energy
  have q : 0 ≤ H := by linarith
  unfold A
  rw [abs_div,abs_of_pos (by positivity : 0 < (1+4*x^2)^2),abs_mul,abs_mul,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos hg,abs_of_pos (by positivity : 0 < 1+4*H),b]
  have z := mul_nonneg (sq_nonneg (√12*|x|-1))
    (by positivity : 0 ≤ (√12*|x|)^2+2*(√12*|x|)+9)
  rw [mul_pow,k,sq_abs] at z
  field_simp
  nlinarith [show 12*x^2 = (√12*|x|)^2 by rw [mul_pow,k,sq_abs]]

abbrev EllipticTangent := @exercise_5_1_1_a
abbrev EllipticReflection := @exercise_5_1_1_b
abbrev SineRadians := @exercise_5_1_2_a
abbrev SineDegrees := @exercise_5_1_2_b
abbrev CosineRadians := @exercise_5_1_2_c
abbrev CosineDegrees := @exercise_5_1_2_d
abbrev RotatingWater := @exercise_5_1_3_a
abbrev WaterProfile := @exercise_5_1_3_b
abbrev OffsetAxis := @exercise_5_1_3_c
abbrev SlidingComponents := @exercise_5_1_4_a
abbrev HorizontalPeak := @exercise_5_1_4_b

end
end Zorich.MathematicalAnalysis1.Chapter05
