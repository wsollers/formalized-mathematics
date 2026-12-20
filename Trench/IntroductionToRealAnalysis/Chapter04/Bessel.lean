import Trench.IntroductionToRealAnalysis.Chapter04.BoundaryValues

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter04
open Filter Set Real Lebl.BasicAnalysis1.Chapter02 Lebl.BasicAnalysis1.Chapter06
open scoped Topology

def cylindricalCoeff (p k : ℕ) : ℝ := 1/(k.factorial*(k+p).factorial:ℝ)
def auxiliaryB (p : ℕ) := value (cylindricalCoeff p) 0
def cylindrical (p : ℕ) (x : ℝ) := (x/2)^p * auxiliaryB p (-(x/2)^2)

lemma cylindricalInside (p : ℕ) (r : ℝ) : inside (cylindricalCoeff p) r := by
  intro z _
  apply majorize (summable_pow_div_factorial |z|)
  filter_upwards with k
  have h : (1:ℝ) ≤ (k+p).factorial := by exact_mod_cast Nat.factorial_pos _
  rw [Power,p106_l65,cylindricalCoeff,abs_mul,abs_pow,abs_of_pos (by positivity)]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h (pow_nonneg (abs_nonneg z) k)]

lemma cylindricalValue (p : ℕ) (z : ℝ) :
    OrderedSum (Power (cylindricalCoeff p) z) (auxiliaryB p z) := by
  simpa [auxiliaryB] using (p240_l142 (cylindricalInside p (|z|+1))
    (show |z-0| < |z|+1 by simp)).2

-- @287:34-46 BesselSeriesAtEveryRealArgument
theorem p287_l34 (p : ℕ) (x : ℝ) :
    OrderedSum (fun k => (-1:ℝ)^k/(k.factorial*(k+p).factorial:ℝ)*(x/2)^(2*k+p))
      (cylindrical p x) := by
  convert! scaleOrdered ((x/2)^p) (cylindricalValue p (-(x/2)^2)) using 1
  ext k
  rw [Power,p106_l65,cylindricalCoeff,pow_add,pow_mul,neg_pow]; ring_nf
  rw [show (-1/4:ℝ) = -1*(1/4) by ring, mul_pow]; ring
  all_goals rfl

lemma auxiliaryBDeriv (p : ℕ) (z : ℝ) :
    HasDerivAt (auxiliaryB p) (auxiliaryB (p+1) z) z := by
  have e : dc (cylindricalCoeff p) = cylindricalCoeff (p+1) := by
    ext k
    rw [dc,cylindricalCoeff,cylindricalCoeff,idx,Nat.factorial_succ,
      show k+1+p = k+(p+1) by omega]
    push_cast; field_simp
  have t := (theorem_4_5_4 (cylindricalInside p (|z|+1)) (show |z-0| < |z|+1 by simp)).1
  rw [e] at t
  exact t

lemma auxiliaryBShift (p : ℕ) (z : ℝ) :
    auxiliaryB p z = (p+1:ℝ)*auxiliaryB (p+1) z + z*auxiliaryB (p+2) z := by
  have t := scaleOrdered z (cylindricalValue (p+2) z)
  let f (k : ℕ) := (k:ℝ)*Power (cylindricalCoeff (p+1)) z k
  have e : Tail f 1 = fun k => z*Power (cylindricalCoeff (p+2)) z k := by
    ext k
    simp only [Tail,definition_2_1_14,f,Power,p106_l65,cylindricalCoeff,pow_succ,
      Nat.factorial_succ k,show k+1+(p+1) = k+(p+2) by omega]
    push_cast; field_simp
  rw [← e,p089_l24,show prefixSum f 1 = 0 by simp [prefixSum,f],zero_add] at t
  apply theorem_4_3_2 (cylindricalValue p z)
  convert addOrdered (scaleOrdered (p+1:ℝ) (cylindricalValue (p+1) z)) t using 1
  ext k
  simp only [f,Power,p106_l65,cylindricalCoeff,← Nat.add_assoc,Nat.factorial_succ (k+p)]
  push_cast; field_simp; ring

lemma scaledBDeriv (p : ℕ) (x : ℝ) :
    HasDerivAt (fun y => auxiliaryB p (-(y/2)^2))
      (-(x/2)*auxiliaryB (p+1) (-(x/2)^2)) x := by
  convert! (auxiliaryBDeriv p _).comp x (((hasDerivAt_id' x).div_const 2).pow 2).neg using 1
  all_goals norm_num [Pi.pow_def,Pi.neg_def,Function.comp_def] <;> ring

-- @287:47-49 BesselOrderZeroDerivative
theorem exercise_4_5_11_a (x : ℝ) : HasDerivAt (cylindrical 0) (-cylindrical 1 x) x := by
  unfold cylindrical; simpa using! scaledBDeriv 0 x

lemma cylindricalShift (p : ℕ) (x : ℝ) :
    cylindrical p x + cylindrical (p+2) x = (p+1:ℝ)*(x/2)^p*auxiliaryB (p+1) (-(x/2)^2) := by
  unfold cylindrical
  rw [auxiliaryBShift p,pow_add]; ring

-- @287:50-53 BesselAdjacentOrderDerivative
theorem exercise_4_5_11_b (p : ℕ) (x : ℝ) :
    HasDerivAt (cylindrical (p+1)) ((cylindrical p x-cylindrical (p+2) x)/2) x := by
  convert! (((hasDerivAt_id' x).div_const 2).pow (p+1)).mul (scaledBDeriv (p+1) x) using 1
  rw [show cylindrical p x = _ from eq_sub_of_add_eq (cylindricalShift p x)]
  simp only [Pi.pow_apply,Pi.mul_apply,cylindrical,pow_succ,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
  ring

lemma cylindricalDiff (p : ℕ) (x : ℝ) : DifferentiableAt ℝ (cylindrical p) x := by
  cases p with
  | zero => exact (exercise_4_5_11_a x).differentiableAt
  | succ p => exact (exercise_4_5_11_b p x).differentiableAt

lemma cylindricalFirst (p : ℕ) (x : ℝ) :
    x*deriv (cylindrical p) x = p*cylindrical p x-x*cylindrical (p+1) x := by
  cases p with
  | zero => rw [(exercise_4_5_11_a x).deriv]; simp
  | succ p =>
    rw [(exercise_4_5_11_b p x).deriv,show cylindrical p x = _ from
      eq_sub_of_add_eq (cylindricalShift p x)]
    simp only [Pi.pow_apply,Pi.mul_apply,cylindrical,pow_succ,Nat.cast_add,Nat.cast_one]
    ring

-- @287:54-57 CylindricalDifferentialEquation
theorem exercise_4_5_11_c (p : ℕ) (x : ℝ) :
    x^2*deriv (deriv (cylindrical p)) x+x*deriv (cylindrical p) x+
      (x^2-(p:ℝ)^2)*cylindrical p x = 0 := by
  have d : DifferentiableAt ℝ (deriv (cylindrical p)) x := by
    cases p with
    | zero =>
      rw [show deriv (cylindrical 0) = fun y => -cylindrical 1 y from
        funext fun y => (exercise_4_5_11_a y).deriv]
      exact (cylindricalDiff 1 x).neg
    | succ p =>
      rw [show deriv (cylindrical (p+1)) = fun y => (cylindrical p y-cylindrical (p+2) y)/2 from
        funext fun y => (exercise_4_5_11_b p y).deriv]
      exact ((cylindricalDiff p x).sub (cylindricalDiff (p+2) x)).div_const _
  have h := (hasDerivAt_id' x).mul d.hasDerivAt
  have k := ((cylindricalDiff p x).hasDerivAt.const_mul (p:ℝ)).sub
    ((hasDerivAt_id' x).mul (cylindricalDiff (p+1) x).hasDerivAt)
  simp only [Pi.mul_def] at h
  rw [show (fun y => y*deriv (cylindrical p) y) =
    (fun y => p*cylindrical p y-y*cylindrical (p+1) y) from funext (cylindricalFirst p)] at h
  have u := h.unique k
  have v := cylindricalFirst (p+1) x
  rw [(exercise_4_5_11_b p x).deriv] at u v
  push_cast at v
  linear_combination x*u + (p:ℝ) * cylindricalFirst p x + x*v

abbrev BesselSeriesAtEveryRealArgument := @p287_l34 -- 287:34-46
abbrev BesselOrderZeroDerivative := @exercise_4_5_11_a -- 287:47-49
abbrev BesselAdjacentOrderDerivative := @exercise_4_5_11_b -- 287:50-53
abbrev CylindricalDifferentialEquation := @exercise_4_5_11_c -- 287:54-57

end Trench.IntroductionToRealAnalysis.Chapter04
