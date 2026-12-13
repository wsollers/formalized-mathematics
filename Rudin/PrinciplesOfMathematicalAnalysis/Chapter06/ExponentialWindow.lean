import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.Oscillation

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

open Real
def exercise_6_14_window (x : ℝ) := RiemannIntegral (fun t => sin (exp t)) x (x+1)
noncomputable abbrev ExponentialSineWindow := @exercise_6_14_window

theorem exercise_6_14 (x : ℝ) :
    exp x * |ExponentialSineWindow x| < 2 ∧
    |exp x * ExponentialSineWindow x -
      (cos (exp x) - exp (-1)*cos (exp (x+1)))| < 3*exp (-x) := by
  have D (t : ℝ) : HasDerivAt (fun s => exp (-s)) (-exp (-t)) t := by
    simpa using! (hasDerivAt_id' t).neg.exp
  have U := helper_phase_estimate (F := exp) (A := fun t => exp (-t))
    (B := fun t => exp (-t)) (lt_add_one x) (by fun_prop) (by fun_prop)
    (by fun_prop) (fun _ _ => exp_pos _) (fun _ _ => exp_pos _)
    (fun t _ => by rw [exp_neg,one_div,inv_inv]; exact hasDerivAt_exp t) (fun t _ => D t)
  constructor
  · apply (mul_lt_mul_of_pos_left U.1 (exp_pos x)).trans_eq
    rw [exp_neg]; have := exp_pos x; field_simp
  have E (t : ℝ) : HasDerivAt (fun s => exp (-s)^2) (-(2*exp (-t)^2)) t := by
    convert! (D t).pow 2 using 1
    ring
  let r := RiemannIntegral (fun t => cos (exp t)*exp (-t)) x (x+1)
  have R : |r| ≤ 2*exp (-x)^2 := by
    apply helper_phase_error (F := exp) (A := fun t => exp (-t)^2)
      (B := fun t => 2*exp (-t)^2) (f := fun t => exp (-t)) (lt_add_one x).le
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (fun _ _ => by positivity) (fun _ _ => by positivity) _ (fun t _ => E t)
    intro t ht
    convert! ((hasDerivAt_exp t).sin.mul (E t)) using 1
    rw [exp_neg]; have := exp_pos t; field_simp
  have T : ExponentialSineWindow x + r = _ := U.2
  have J : exp x * ExponentialSineWindow x -
      (cos (exp x) - exp (-1)*cos (exp (x+1))) = -(exp x*r) := by
    rw [eq_sub_of_add_eq T,show -(x+1) = -x + -1 by ring,exp_add (-x),exp_neg x]
    have := exp_pos x
    field_simp; ring
  rw [J,abs_neg,abs_mul,abs_of_pos (exp_pos x)]
  apply (mul_le_mul_of_nonneg_left R (exp_pos x).le).trans_lt
  rw [exp_neg]; have := exp_pos x; field_simp; norm_num
noncomputable abbrev ExponentialPhaseDecayAndRemainder := @exercise_6_14

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
