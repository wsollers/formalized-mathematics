import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Primitive
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open Real
local notation "P" => Fin 2 → ℝ
local notation "G" => definition_10_5

def exercise_10_4_first := G (0 : Fin 2) (fun x : P => exp (x 0) * cos (x 1) - 1)
noncomputable abbrev PolarFirstUpdate := @exercise_10_4_first

def exercise_10_4_second := G (1 : Fin 2) (fun x : P => (1 + x 0) * tan (x 1))
noncomputable abbrev PolarSecondUpdate := @exercise_10_4_second

def exercise_10_4_map (x : P) : P := ![exp (x 0) * cos (x 1) - 1, exp (x 0) * sin (x 1)]
noncomputable abbrev ShiftedPolarMap := @exercise_10_4_map

local notation "A" => exercise_10_4_first
local notation "B" => exercise_10_4_second
local notation "F" => exercise_10_4_map

theorem exercise_10_4 : F =ᶠ[𝓝 0] B ∘ A := by
  have h : Continuous (fun x : P => cos (x 1)) := by fun_prop
  filter_upwards [h.continuousAt.eventually_ne (x := (0 : P)) (show cos ((0 : P) 1) ≠ 0 by simp)] with x hx
  funext i
  fin_cases i
  · rfl
  simp [exercise_10_4_first,exercise_10_4_second,exercise_10_4_map,definition_10_5,Real.tan_eq_sin_div_cos]
  field_simp
  <;> ring
noncomputable abbrev ExponentialPrimitiveFactors := @exercise_10_4

local notation "L" => ContinuousLinearMap.id ℝ (P)

theorem exercise_10_4_jacobians :
    HasFDerivAt A L 0 ∧ HasFDerivAt B L 0 ∧ HasFDerivAt F L 0 := by
  have a := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) (0 : P)
  have b := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) (0 : P)
  have u : HasFDerivAt A L 0 := by
    apply hasFDerivAt_pi'.mpr
    intro i
    fin_cases i
    · simpa [exercise_10_4_first,definition_10_5] using! (a.exp.mul b.cos).sub_const 1
    exact b
  have t := (Real.hasDerivAt_tan (x := (0 : P) 1) (by simp)).comp_hasFDerivAt 0 b
  have v : HasFDerivAt B L 0 := by
    apply hasFDerivAt_pi'.mpr
    intro i
    fin_cases i
    · exact a
    simpa [Function.comp_def,exercise_10_4_second,definition_10_5] using! (a.const_add 1).mul t
  have z : A 0 = 0 := by simp [exercise_10_4_first,definition_10_5]
  have w : HasFDerivAt B L (A 0) := by rw [z]; exact v
  exact ⟨u,v,(w.comp 0 u).congr_of_eventuallyEq exercise_10_4⟩
noncomputable abbrev PolarFactorJacobians := @exercise_10_4_jacobians

theorem exercise_10_4_reverse :
    F =ᶠ[𝓝 0] G (0 : Fin 2) (fun x : P => √(exp (x 0)^2 - x 1^2) - 1) ∘
      G (1 : Fin 2) (fun x : P => exp (x 0) * sin (x 1)) := by
  have h : Continuous (fun x : P => cos (x 1)) := by fun_prop
  filter_upwards [h.continuousAt (lt_mem_nhds (show 0 < cos ((0 : P) 1) by simp))] with x hx
  funext i
  fin_cases i
  · change exp (x 0) * cos (x 1) - 1 = √(exp (x 0)^2 - (exp (x 0)*sin (x 1))^2) - 1
    rw [show exp (x 0)^2 - (exp (x 0)*sin (x 1))^2 = (exp (x 0) * cos (x 1))^2 by
      rw [mul_pow,mul_pow,show cos (x 1)^2 = 1 - sin (x 1)^2 by linarith [sin_sq_add_cos_sq (x 1)]]; ring,Real.sqrt_sq (mul_nonneg
        (exp_pos _).le (le_of_lt hx))]
  rfl
noncomputable abbrev PolarReverseFactors := @exercise_10_4_reverse

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
