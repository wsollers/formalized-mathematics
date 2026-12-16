import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Instances.RealVectorSpace

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section
open Real

theorem exercise_8_6 {f : ℝ → ℝ} (E : ∀ x y, f x * f y = f (x+y))
    (C : Continuous f) : f = 0 ∨ ∃ c : ℝ, ∀ x, f x = exp (c*x) := by
  by_cases N : f = 0
  · exact Or.inl N
  right
  have P (x : ℝ) : 0 < f x := by
    have A : f (x/2) ≠ 0 := by
      intro h
      apply N
      ext y
      have T := E (x/2) (y-x/2)
      rw [h,zero_mul,add_sub_cancel] at T
      exact T.symm
    rw [← add_halves x,← E,← sq]
    exact sq_pos_of_ne_zero A
  have R (x y : ℝ) : log (f (x+y)) = log (f x) + log (f y) := by
    rw [← E,log_mul (P x).ne' (P y).ne']
  let g : ℝ →+ ℝ :=
    { toFun := fun x => log (f x)
      map_zero' := by have T := R 0 0; rw [zero_add] at T; linarith
      map_add' := R }
  have D : Continuous g := C.log fun x => (P x).ne'
  refine ⟨g 1, fun x => ?_⟩
  have A : log (f x) = g 1*x := by
    have W : g (x * 1) = x * g 1 := (g.toRealLinearMap D).map_smul x 1
    rw [mul_one,mul_comm] at W
    exact W
  rw [← A,exp_log (P x)]
noncomputable abbrev ExponentialEquation := @exercise_8_6

theorem exercise_8_6_nonzero {f : ℝ → ℝ} (E : ∀ x y, f x * f y = f (x+y))
    (N : f ≠ 0) (H : Differentiable ℝ f ∨ Continuous f) :
    ∃ c : ℝ, ∀ x, f x = exp (c*x) := by
  exact (exercise_8_6 E (H.elim Differentiable.continuous id)).resolve_left N
noncomputable abbrev NonzeroExponentialEquation := @exercise_8_6_nonzero

theorem exercise_8_7 {x : ℝ} (h : 0 < x) (H : x < π/2) :
    2/π < sin x/x ∧ sin x/x < 1 := by
  exact ⟨(lt_div_iff₀ h).mpr (mul_lt_sin h H),(div_lt_one h).mpr (sin_lt h)⟩
noncomputable abbrev JordanBounds := @exercise_8_7

theorem exercise_8_8 (n : ℕ) (x : ℝ) : |sin (n*x)| ≤ n*|sin x| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,sin_add,add_mul,one_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans ih)
      (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))
noncomputable abbrev MultipleAngleBound := @exercise_8_8

theorem exercise_8_8_fraction : |sin ((1/2)*π)| > (1/2)*|sin π| := by
  rw [one_div,inv_mul_eq_div,sin_pi_div_two,sin_pi]
  norm_num
noncomputable abbrev FractionalAngleCounterexample := @exercise_8_8_fraction

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
