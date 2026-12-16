import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.AngularIndex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open Real MeasureTheory
local notation "R" n:max => Fin n → ℝ
local notation "η" => example_10_36
local notation "γ" => example_10_36_circle
local notation "idx" => Chapter08.helper_index
variable {a b : ℝ} {g : ℝ → R 2}

local notation "Z" => helper_complex_path
local notation "H" => helper_angular_period
local notation "D" => Icc (0:ℝ) (2*π)

theorem helper_angle_derivative (i j : Fin 2) {x : R 2} (h : x i ≠ 0) (v : R 2) :
    fderiv ℝ (fun y : R 2 => arctan (y j / y i)) x v =
      (v j * x i - x j * v i) / (x i ^ 2 + x j ^ 2) := by
  have d : DifferentiableAt ℝ (fun y : R 2 => arctan (y j / y i)) x := by
    exact (Real.hasDerivAt_arctan _).differentiableAt.comp x (show DifferentiableAt ℝ (fun y : R 2 => y j / y i) x by fun_prop (disch := exact h))
  apply (d.hasFDerivAt.hasLineDerivAt v).unique
  have a (k : Fin 2) : HasDerivAt (fun t : ℝ => (x + t • v) k) (v k) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (v k)).const_add (x k)
  have b := ((a j).div (a i) (by simpa using h)).arctan
  unfold HasLineDerivAt
  apply HasDerivAt.congr_deriv b
  simp
  <;> field_simp
  <;> ring
noncomputable abbrev AngleChartDerivative := @helper_angle_derivative

theorem exercise_10_21_d (x : R 2) (I : Fin 1 → Fin 2) :
    (x 0 ≠ 0 → definition_10_18_df (fun y : R 2 => arctan (y 1 / y 0)) I x = η I x) ∧
    (x 1 ≠ 0 → definition_10_18_df (fun y : R 2 => -arctan (y 0 / y 1)) I x = η I x) ∧
    ¬definition_10_34 ({0}ᶜ : Set (R 2)) η := by
  refine ⟨fun a => ?_,fun b => ?_,example_10_36_nonexact⟩
  · rw [definition_10_18_df,helper_angle_derivative 0 1 a]
    unfold example_10_36
    generalize I 0 = i
    fin_cases i <;> simp
  rw [definition_10_18_df,fderiv_fun_neg,ContinuousLinearMap.neg_apply,helper_angle_derivative 1 0 b]
  unfold example_10_36
  generalize I 0 = i
  fin_cases i <;> simp [add_comm,neg_div]
noncomputable abbrev AngularLocalPrimitives := @exercise_10_21_d

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
