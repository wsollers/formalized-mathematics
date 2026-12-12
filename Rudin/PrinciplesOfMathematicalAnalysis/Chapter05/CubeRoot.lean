import Rudin.PrinciplesOfMathematicalAnalysis.Chapter05.NewtonStep
import Mathlib.Analysis.Calculus.Deriv.Inverse

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
open Filter Topology Set
open Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
variable {a b x y m : ℝ} {f g F G : ℝ → ℝ}

open Function

theorem helper_cube_root_exists : ∃ u : ℝ → ℝ, ∀ t, u t ^ 3 = t := by
  have E (t : ℝ) : ∃ y : ℝ, y^3 = t := by
    have P : |t| < (|t|+1)^3 := by
      nlinarith [abs_nonneg t,sq_nonneg |t|,show 0 ≤ |t|^3 by positivity]
    obtain ⟨y,_,hy⟩ := (theorem_4_23 (f := fun z => z^3)
      (by linarith [abs_nonneg t] : -(|t|+1) ≤ |t|+1) (by fun_prop)).1
        (show t ∈ Ioo ((- (|t|+1)) ^ 3) ((|t|+1)^3) from
          ⟨by rw [neg_pow]; norm_num; linarith [neg_le_abs t],(le_abs_self t).trans_lt P⟩)
    exact ⟨y,hy⟩
  choose u hu using E
  exact ⟨u,hu⟩
noncomputable abbrev ExistenceOfRealCubeRoot := @helper_cube_root_exists

theorem exercise_5_25_f (h : ∀ t, f t ^ 3 = t) (hx : x ≠ 0) :
    let z := fun n : ℕ => (exercise_5_25_step f (deriv f))^[n] x
    (∀ n, z n = (-2:ℝ)^n*x) ∧ Tendsto (fun n => |z n|) atTop atTop ∧
      ¬DifferentiableAt ℝ f 0 := by
  intro z
  have S : StrictMono (fun t : ℝ => t^3) := Odd.strictMono_pow (by decide)
  have H : Monotone f := fun t u htu => S.le_iff_le.mp (by change f t ^ 3 ≤ f u ^ 3; rwa [h,h])
  have C := H.continuous_of_surjective fun y => ⟨y^3,S.injective (h _)⟩
  have E (t : ℝ) (ht : t ≠ 0) : exercise_5_25_step f (deriv f) t = -2*t := by
    have hf : f t ≠ 0 := by intro e; apply ht; rw [← h t,e]; norm_num
    have D : HasDerivAt f (3*(f t)^2)⁻¹ t :=
      HasDerivAt.of_local_left_inverse (f := fun y => y^3) C.continuousAt
        (by simpa using hasDerivAt_pow 3 (f t)) (by positivity) (Eventually.of_forall h)
    unfold exercise_5_25_step
    rw [D.deriv,div_inv_eq_mul]
    linarith [h t]
  have Z (n : ℕ) : z n = (-2:ℝ)^n*x := by
    induction n with
    | zero => simp [z]
    | succ n ih =>
      rw [show z (n+1) = exercise_5_25_step f (deriv f) (z n) from iterate_succ_apply' _ _ _,ih,E]
      · ring
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hx
  refine ⟨Z,?_,fun d => ?_⟩
  · simp_rw [Z,abs_mul,abs_pow,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).atTop_mul_const (abs_pos.mpr hx)
  have A := (d.hasDerivAt.pow 3).deriv
  have e : f 0 = 0 := by simpa using h 0
  have q : f^3 = (fun t => t) := funext h
  rw [q,e,(hasDerivAt_id' (0:ℝ)).deriv] at A
  norm_num at A
noncomputable abbrev NewtonCubeRootAlternatingEscape := @exercise_5_25_f

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
