import Zorich.MathematicalAnalysis1.Chapter05.StudyProblems
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Zorich.MathematicalAnalysis1.Chapter05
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
  refine ⟨Iff.rfl,Iff.rfl,?_⟩; field_simp <;> ring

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

-- PDF 284:17–20. On the ice the outward normal is (1,2y).
-- Write u = √(1−y). Unlike the height itself, this parameter gives
-- a regular clock even when the particle is released from rest.
namespace Iceberg

def height (u : ℝ) := 1 - u^2
def horizontal (u : ℝ) := 1 - height u ^ 2
def normalLength (u : ℝ) := √(1 + 4*height u ^ 2)
def clockRate (g u : ℝ) := 2*normalLength u / √(2*g)
def clock (g u : ℝ) := ∫ s in (0 : ℝ)..u, clockRate g s
def verticalSpeed (g u : ℝ) := -√(2*g) * u / normalLength u
def horizontalSpeed (g u : ℝ) := -2 * height u * verticalSpeed g u

-- Accelerating twice along x+y²=1 gives aₓ+2y aᵧ=−2vᵧ².
-- Thus the reaction per unit mass is this coefficient times (1,2y).
def reaction (g u : ℝ) :=
  (2*g*height u - 2*verticalSpeed g u ^ 2) / normalLength u ^ 2

def releasePolynomial (y : ℝ) := 4*y^3 + 3*y - 2

private theorem lengthPositive (u) : 0 < normalLength u := sqrt_pos.mpr (by positivity)

private theorem lengthSquared (u) : normalLength u ^ 2 = 1 + 4*height u ^ 2 :=
  sq_sqrt (by positivity)

private theorem energy {g : ℝ} (gravity : 0 < g) (u) :
    horizontalSpeed g u ^ 2 + verticalSpeed g u ^ 2 = 2*g*(1 - height u) := by
  calc
    _ = (normalLength u * verticalSpeed g u)^2 := by
      rw [mul_pow, lengthSquared, horizontalSpeed]
      ring
    _ = _ := by
      rw [verticalSpeed, mul_div_cancel₀ _ (lengthPositive u).ne', mul_pow, neg_sq,
        sq_sqrt (by positivity), height]
      ring

private theorem pressure {g : ℝ} (gravity : 0 < g) (u) :
    reaction g u = 2*g * releasePolynomial (height u) / normalLength u ^ 4 := by
  have balance : normalLength u ^ 2 * verticalSpeed g u ^ 2 = 2*g*(1 - height u) := by
    rw [← energy gravity u, lengthSquared, horizontalSpeed]
    ring
  have nonzero := lengthPositive u
  rw [reaction, releasePolynomial]
  field_simp
  linear_combination -balance + g*height u * lengthSquared u

private theorem reactionBalance (g u : ℝ) :
    reaction g u + 2 * height u * (2 * height u * reaction g u - g) =
      -2 * verticalSpeed g u ^ 2 := by
  have identity : reaction g u * normalLength u ^ 2 =
      2*g*height u - 2*verticalSpeed g u ^ 2 := by
    rw [reaction, div_mul_cancel₀ _ (pow_ne_zero _ (lengthPositive u).ne')]
  rw [lengthSquared] at identity
  linarith

-- The speed obtained from the energy identity must actually solve
-- Newton's equations. Derivatives below are taken with respect to u,
-- so each time derivative acquires the positive factor dt/du.
structure ContactMotion (g : ℝ) : Prop where
  start : clock g 0 = 0 ∧ horizontal 0 = 0 ∧ height 0 = 1 ∧
    horizontalSpeed g 0 = 0 ∧ verticalSpeed g 0 = 0
  forward : StrictMono (clock g)
  regular : ∀ u, 0 < clockRate g u ∧ HasDerivAt (clock g) (clockRate g u) u
  position : ∀ u, horizontal u + height u ^ 2 = 1 ∧
    HasDerivAt horizontal (clockRate g u * horizontalSpeed g u) u ∧
    HasDerivAt height (clockRate g u * verticalSpeed g u) u
  acceleration : ∀ u, HasDerivAt (horizontalSpeed g) (clockRate g u * reaction g u) u ∧
    HasDerivAt (verticalSpeed g) (clockRate g u * (2 * height u * reaction g u - g)) u
  speed : ∀ u, horizontalSpeed g u ^ 2 + verticalSpeed g u ^ 2 = 2*g*(1 - height u)
  normal : ∀ u, reaction g u = 2*g * releasePolynomial (height u) / normalLength u ^ 4

private theorem contact {g : ℝ} (gravity : 0 < g) : ContactMotion g := by
  have positive : 0 < √(2*g) := by positivity
  have rate (u) : 0 < clockRate g u :=
    div_pos (mul_pos (by norm_num) (lengthPositive _)) positive
  have time (u) : HasDerivAt (clock g) (clockRate g u) u := by
    have continuous : Continuous (clockRate g) := by
      unfold clockRate normalLength height
      fun_prop
    exact intervalIntegral.integral_hasDerivAt_right (continuous.intervalIntegrable _ _)
      continuous.aestronglyMeasurable.stronglyMeasurableAtFilter continuous.continuousAt
  have down (u) : HasDerivAt height (-2*u) u := by
    convert! (hasDerivAt_pow 2 u).const_sub 1 using 1
    norm_num
  have vertical (u) : HasDerivAt height (clockRate g u * verticalSpeed g u) u := by
    have length := lengthPositive u
    convert! down u using 1
    unfold clockRate verticalSpeed
    field_simp
  refine ⟨by norm_num [clock, height, horizontal, horizontalSpeed, verticalSpeed],
    strictMono_of_deriv_pos (fun u => by rw [(time u).deriv]; exact rate u),
    fun u => ⟨rate u, time u⟩, ?_, ?_, energy gravity, pressure gravity⟩
  · intro u
    refine ⟨by unfold horizontal; ring, ?_, vertical u⟩
    convert! ((vertical u).pow 2).const_sub 1 using 1
    norm_num [horizontalSpeed]
    ring
  · intro u
    have length := lengthPositive u
    have stretch : HasDerivAt normalLength (-8 * height u * u / normalLength u) u := by
      convert! ((((down u).pow 2).const_mul 4).const_add 1).sqrt
        (by change 1 + 4 * height u ^ 2 ≠ 0; positivity) using 1
      norm_num [normalLength]
      ring
    have acceleration : 2 * height u * reaction g u - g =
        (-g - 4 * height u * verticalSpeed g u ^ 2) / normalLength u ^ 2 := by
      rw [eq_div_iff (pow_ne_zero _ length.ne'), lengthSquared]
      linear_combination 2 * height u * reactionBalance g u
    have verticalAcceleration : HasDerivAt (verticalSpeed g)
        (clockRate g u * (2 * height u * reaction g u - g)) u := by
      rw [acceleration]
      convert! ((hasDerivAt_id' u).const_mul (-√(2*g))).div stretch length.ne' using 1
      unfold clockRate verticalSpeed
      field_simp
      linear_combination normalLength u ^ 2 * sq_sqrt (show 0 ≤ 2*g by positivity)
    refine ⟨?_, verticalAcceleration⟩
    convert! ((vertical u).const_mul (-2)).mul verticalAcceleration using 1
    linear_combination clockRate g u * reactionBalance g u

theorem increasingRelease : StrictMono releasePolynomial := by
  intro x y xy
  have cubes : x^3 < y^3 := (show Odd (3 : ℕ) from ⟨1, rfl⟩).pow_lt_pow.mpr xy
  unfold releasePolynomial
  linarith

private theorem uniqueRelease : ∃! h ∈ Set.Ioo (0 : ℝ) 1, releasePolynomial h = 0 := by
  obtain ⟨h, hh, root⟩ := intermediate_value_Ioo zero_le_one
    (show ContinuousOn releasePolynomial _ by unfold releasePolynomial; fun_prop)
    (show (0 : ℝ) ∈ Set.Ioo (releasePolynomial 0) (releasePolynomial 1) by
      norm_num [releasePolynomial])
  exact ⟨h, ⟨hh, root⟩, fun z hz => increasingRelease.injective (hz.2.trans root.symm)⟩

-- Let w be the downward speed at the release height h. In flight
-- time t, the horizontal speed remains 2hw and gravity changes only
-- the vertical speed. Ground time is the positive quadratic root.
def flightX (h w t : ℝ) := 1 - h^2 + 2*h*w*t
def flightY (g h w t : ℝ) := h - w*t - g*t^2/2
def groundTime (g w : ℝ) := (√3 - 1) * w / g

structure FreeFlight (g h w : ℝ) : Prop where
  start : flightX h w 0 = 1 - h^2 ∧ flightY g h w 0 = h
  rates : ∀ t, HasDerivAt (flightX h w) (2*h*w) t ∧
    HasDerivAt (flightY g h w) (-w - g*t) t
  acceleration : ∀ t, HasDerivAt (deriv (flightX h w)) 0 t ∧
    HasDerivAt (deriv (flightY g h w)) (-g) t
  separation : ∀ t, 0 < t → 1 < flightX h w t + flightY g h w t ^ 2
  duration : 0 < groundTime g w
  above : ∀ t ∈ Set.Ico 0 (groundTime g w), 0 < flightY g h w t
  landing : flightY g h w (groundTime g w) = 0 ∧
    flightX h w (groundTime g w) = 1 + (2 * √3 - 3) * h^2

private theorem flight {g h w : ℝ} (gravity : 0 < g) (speed : 0 < w)
    (release : w^2 = g*h) : FreeFlight g h w := by
  have xRate (t) : HasDerivAt (flightX h w) (2*h*w) t := by
    simpa only [mul_one] using! ((hasDerivAt_id' t).const_mul (2*h*w)).const_add (1 - h^2)
  have yRate (t) : HasDerivAt (flightY g h w) (-w - g*t) t := by
    convert! (((hasDerivAt_id' t).const_mul w).const_sub h).sub
      (((hasDerivAt_pow 2 t).const_mul g).div_const 2) using 1
    norm_num
    ring
  have root : (√3 : ℝ)^2 = 3 := sq_sqrt (by norm_num)
  have duration : 0 < groundTime g w :=
    div_pos (mul_pos (sub_pos.mpr (by nlinarith [sqrt_nonneg (3 : ℝ)] : 1 < √3)) speed) gravity
  have land : flightY g h w (groundTime g w) = 0 := by
    unfold flightY groundTime
    field_simp
    rw [release]
    linear_combination -g*h * root
  refine ⟨by simp [flightX, flightY], fun t => ⟨xRate t, yRate t⟩, ?_, ?_, duration, ?_,
    land, ?_⟩
  · intro t
    rw [funext fun t => (xRate t).deriv, funext fun t => (yRate t).deriv]
    exact ⟨hasDerivAt_const _ _, by simpa using! ((hasDerivAt_id' t).const_mul g).const_sub (-w)⟩
  · intro t ht
    have clearance : flightX h w t + flightY g h w t ^ 2 =
        1 + g*w*t^3 + g^2*t^4/4 := by
      unfold flightX flightY
      linear_combination t^2 * release
    rw [clearance]
    exact lt_trans (lt_add_of_pos_right _ (by positivity)) (lt_add_of_pos_right _ (by positivity))
  · intro t ht
    rw [← land]
    have drop : flightY g h w t - flightY g h w (groundTime g w) =
        (groundTime g w - t) * (w + g*(groundTime g w + t)/2) := by
      unfold flightY
      ring
    exact sub_pos.mp (drop.symm ▸ mul_pos (sub_pos.mpr ht.2)
      (add_pos_of_pos_of_nonneg speed (by have := ht.1; positivity)))
  · unfold flightX groundTime
    field_simp
    linear_combination 2*h*(√3-1) * release

structure Departure (g h : ℝ) : Prop where
  range : h ∈ Set.Ioo (0 : ℝ) 1
  polynomial : releasePolynomial h = 0
  unique : ∀ y, releasePolynomial y = 0 → y = h
  point : let u := √(1-h)
          0 < u ∧ u < 1 ∧ 0 < clock g u ∧ height u = h ∧ horizontal u = 1 - h^2
  parameter : ∀ t ∈ Set.Icc 0 (clock g (√(1-h))),
    ∃! u, u ∈ Set.Icc (0 : ℝ) (√(1-h)) ∧ clock g u = t
  onIce : ∀ u ∈ Set.Icc (0 : ℝ) (√(1-h)), 0 ≤ horizontal u ∧ h ≤ height u
  before : ∀ u ∈ Set.Ico (0 : ℝ) (√(1-h)), 0 < reaction g u
  zero : reaction g (√(1-h)) = 0
  after : ∀ u, √(1-h) < u → reaction g u < 0
  matching : let u := √(1-h)
             let w := √(g*h)
             horizontalSpeed g u = 2*h*w ∧ verticalSpeed g u = -w
  free : FreeFlight g h (√(g*h))

private theorem departure {g h : ℝ} (gravity : 0 < g) (motion : ContactMotion g)
    (range : h ∈ Set.Ioo (0 : ℝ) 1) (root : releasePolynomial h = 0) :
    Departure g h := by
  let U := √(1-h)
  have positive : 0 < U := sqrt_pos.mpr (sub_pos.mpr range.2)
  have square : U^2 = 1-h := sq_sqrt (sub_nonneg.mpr range.2.le)
  have start := motion.start.1
  have level : height U = h := by unfold height; linarith
  have zero : reaction g U = 0 := by rw [motion.normal, level, root, mul_zero, zero_div]
  have velocity : verticalSpeed g U = -√(g*h) := by
    have balance := reactionBalance g U
    rw [zero, level] at balance
    have down : verticalSpeed g U < 0 := div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (by exact neg_neg_of_pos (by positivity)) positive) (lengthPositive _)
    rw [show g*h = verticalSpeed g U ^ 2 by linarith, sqrt_sq_eq_abs, abs_of_neg down, neg_neg]
  refine ⟨range, root, fun _ same => increasingRelease.injective (same.trans root.symm),
    ⟨positive, by nlinarith [range.1], by rw [← start]; exact motion.forward positive, level,
      by rw [horizontal, level]⟩, ?_, ?_, ?_, zero, ?_, ?_,
    flight gravity (sqrt_pos.mpr (mul_pos gravity range.1)) (sq_sqrt (mul_nonneg gravity.le range.1.le))⟩
  · intro t ht
    have continuous : Continuous (clock g) :=
      continuous_iff_continuousAt.mpr fun u => (motion.regular u).2.continuousAt
    obtain ⟨u, hu, time⟩ := intermediate_value_Icc positive.le continuous.continuousOn
      (show t ∈ Set.Icc (clock g 0) (clock g U) by rwa [start])
    exact ⟨u, ⟨hu, time⟩, fun v hv => motion.forward.injective (hv.2.trans time.symm)⟩
  · intro u hu
    have smaller : u^2 ≤ U^2 := pow_le_pow_left₀ hu.1 hu.2 2
    have low : h ≤ height u := by unfold height; linarith
    have high : height u ≤ 1 := by unfold height; nlinarith
    exact ⟨by unfold horizontal; nlinarith [range.1], low⟩
  · intro u hu
    have smaller : u^2 < U^2 := pow_lt_pow_left₀ hu.2 hu.1 (by decide)
    have above : h < height u := by unfold height; linarith
    have pressurePositive := increasingRelease above
    rw [root] at pressurePositive
    rw [motion.normal]
    exact div_pos (mul_pos (by positivity) pressurePositive) (pow_pos (lengthPositive _) _)
  · intro u hu
    have larger : U^2 < u^2 := pow_lt_pow_left₀ hu positive.le (by decide)
    have below : height u < h := by unfold height; linarith
    have pressureNegative := increasingRelease below
    rw [root] at pressureNegative
    rw [motion.normal]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) pressureNegative)
      (pow_pos (lengthPositive _) _)
  · exact ⟨by change horizontalSpeed g U = _; rw [horizontalSpeed, level, velocity]; ring,
      velocity⟩

end Iceberg

-- The first arc uses u as parameter. The second uses elapsed time
-- since detachment, so its time origin is the last point of the first.
theorem exercise_5_4_9_g {g : ℝ} (gravity : 0 < g) :
    Iceberg.ContactMotion g ∧ ∃ h : ℝ, Iceberg.Departure g h := by
  have motion := Iceberg.contact gravity
  obtain ⟨h, ⟨range, root⟩, _⟩ := Iceberg.uniqueRelease
  exact ⟨motion, h, Iceberg.departure gravity motion range root⟩

abbrev IcebergTrajectory := @exercise_5_4_9_g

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
end Zorich.MathematicalAnalysis1.Chapter05
