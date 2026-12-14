import Zoerich.MathematicalAnalysis1.Chapter05.StudyProblems

namespace Zoerich.MathematicalAnalysis1.Chapter05
noncomputable section
open Real

-- 283:10-21 exercise TangentialNormalPair | Velocity (u,v) and acceleration (a,b): projection and signed normal coefficient.
theorem exercise_5_4_9_a (u v a b : ℝ) (h : 0 < u^2+v^2) :
    let c := (u*a+v*b)/(u^2+v^2)
    let d := (u*b-v*a)/(u^2+v^2)
    (a,b) = (c*u,c*v)+(-d*v,d*u) ∧ u*(-d*v)+v*(d*u) = 0 := by
  dsimp; constructor
  · ext <;> simp <;> field_simp <;> ring
  ring

-- 283:22-25 open exercise exercise_5_4_9_b | Printed numerator is speed rather than squared speed. A circle of radius two at unit angular speed gives ratio one.
-- 283:22-25 counterexample SpeedRadiusMismatch | Uniform motion (2 cos t,2 sin t) has velocity (0,2) and normal acceleration (−2,0) at zero.
theorem exercise_5_4_9_b_obstruction :
    (∀ t : ℝ, (2*cos t)^2+(2*sin t)^2 = 2^2) ∧
    HasDerivAt (fun t => 2*sin t) 2 0 ∧ HasDerivAt (fun t => -2*sin t) (-2) 0 ∧
    (√((0:ℝ)^2+2^2)/√((-2:ℝ)^2+0^2) ≠ 2) := by
  refine ⟨fun t => ?_,by simpa using (hasDerivAt_sin 0).const_mul 2,
    by simpa using (hasDerivAt_sin 0).const_mul (-2),by norm_num⟩
  linear_combination 4*sin_sq_add_cos_sq t

-- 283:22-25 correction CircleNormalAcceleration | Twice differentiating the circle constraint gives r·a=−speed², so the inward component is speed²/r.
theorem exercise_5_4_9_b_corrected {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (x y a b : ℝ) (h : x*a+y*b = -s^2) :
    s^2/(-(x*a+y*b)/r) = r := by rw [h]; field_simp

-- 283:26-33 open exercise exercise_5_4_9_c | The speed ratio repeats the missing square; curvature radius needs regular velocity and nonzero determinant for finite radius.
-- 283:26-33 correction CurvatureRadius | Using the corrected numerator with projected normal acceleration gives speed cubed divided by absolute determinant.
theorem exercise_5_4_9_c_corrected (u v a b : ℝ) (h : 0 < u^2+v^2) (k : u*b-v*a ≠ 0) :
    let d := (u*b-v*a)/(u^2+v^2)
    (u^2+v^2)/√((-d*v)^2+(d*u)^2) = (√(u^2+v^2))^3/|u*b-v*a| := by
  intro d
  rw [show (-d*v)^2+(d*u)^2 = d^2*(u^2+v^2) by ring, sqrt_mul (sq_nonneg _),sqrt_sq_eq_abs]
  unfold d
  rw [abs_div,abs_of_pos h]
  have p := sqrt_pos.mpr h
  field_simp
  nlinarith [sq_sqrt h.le,congrArg (fun t => t^2) (sq_sqrt h.le)]

-- 283:34-39 definition SignedCurvature | Determinant over the cubed speed on regular jets.
def p283_l34 (u v a b : ℝ) := (u*b-v*a)/(√(u^2+v^2))^3

-- 283:40-42 exercise SignedTurning | Orientation agrees with the determinant and spatial dilation scales curvature by inverse length.
theorem exercise_5_4_9_d (u v a b s : ℝ) (hs : 0 < s) (h : 0 < u^2+v^2) :
    (0 < p283_l34 u v a b ↔ v*a < u*b) ∧
    (p283_l34 u v a b < 0 ↔ u*b < v*a) ∧
    p283_l34 (s*u) (s*v) (s*a) (s*b) = p283_l34 u v a b/s := by
  have k := pow_pos (sqrt_pos.mpr h) 3
  unfold p283_l34
  rw [div_pos_iff_of_pos_right k,div_lt_iff₀ k,zero_mul,sub_pos,sub_neg,
    show (s*u)^2+(s*v)^2 = s^2*(u^2+v^2) by ring,sqrt_mul (sq_nonneg _),sqrt_sq hs.le]
  refine ⟨Iff.rfl,Iff.rfl,?_⟩; field_simp; ring

-- 284:4-9 exercise GraphCurvature | Graph parameter gives velocity (1,y′), acceleration (0,y″), and the second derivative controls orientation.
theorem exercise_5_4_9_e (v b : ℝ) :
    p283_l34 1 v 0 b = b/(√(1+v^2))^3 ∧ (0 < p283_l34 1 v 0 b ↔ 0 < b) ∧
    (p283_l34 1 v 0 b < 0 ↔ b < 0) := by
  have p : 0 < (√(1+v^2))^3 := by positivity
  simp [p283_l34,div_pos_iff_of_pos_right p,div_lt_iff₀ p]

-- 284:10-16 open exercise exercise_5_4_9_f | Regular velocity alone does not ensure an osculating circle. A straight line has no finite center satisfying the second contact equation.
-- 284:10-16 counterexample NoStraightOsculator | Along the unit-speed x-axis the squared circle residual has constant second derivative two.
theorem exercise_5_4_9_f_obstruction (a b R : ℝ) :
    deriv (deriv (fun t : ℝ => (t-a)^2+(0-b)^2-R^2)) 0 ≠ 0 := by
  have h : deriv (fun t : ℝ => (t-a)^2+(0-b)^2-R^2) = fun t => 2*(t-a) := by
    ext t; simpa using (((((hasDerivAt_id' t).sub_const a).pow 2).add_const ((0-b)^2)).sub_const (R^2)).deriv
  rw [h,(((hasDerivAt_id' (0:ℝ)).sub_const a).const_mul 2).deriv]; norm_num

-- 284:10-16 correction OsculatingCenter | Center offset satisfying both contact equations has radius squared speed⁶/determinant².
theorem exercise_5_4_9_f_corrected (u v a b : ℝ) (h : u*b-v*a ≠ 0) :
    let q := (u^2+v^2)/(u*b-v*a)
    let X := -q*v
    let Y := q*u
    X*u+Y*v = 0 ∧ X*a+Y*b = u^2+v^2 ∧ X^2+Y^2 = (u^2+v^2)^3/(u*b-v*a)^2 := by
  dsimp
  refine ⟨by ring,?_,?_⟩ <;> field_simp <;> ring

-- 284:17-20 open exercise exercise_5_4_9_g | On x+y²=1 derive speed from energy, determine loss of contact from the normal reaction and match the subsequent free flight up to y=0.

abbrev TangentialNormalPair := @exercise_5_4_9_a
abbrev SpeedRadiusMismatch := @exercise_5_4_9_b_obstruction
abbrev CircleNormalAcceleration := @exercise_5_4_9_b_corrected
abbrev CurvatureRadius := @exercise_5_4_9_c_corrected
abbrev SignedCurvature := @p283_l34
abbrev SignedTurning := @exercise_5_4_9_d
abbrev GraphCurvature := @exercise_5_4_9_e
abbrev NoStraightOsculator := @exercise_5_4_9_f_obstruction
abbrev OsculatingCenter := @exercise_5_4_9_f_corrected

end
end Zoerich.MathematicalAnalysis1.Chapter05
