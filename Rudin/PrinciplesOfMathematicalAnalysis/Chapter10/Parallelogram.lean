import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Square
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open Real MeasureTheory
local notation "P" => Fin 2 → ℝ

def exercise_10_8_linear : (P) →ₗ[ℝ] (P) :=
  Matrix.toLin' !![2,1;1,3]
noncomputable abbrev ParallelogramLinearPart := @exercise_10_8_linear

local notation "L" => exercise_10_8_linear

def exercise_10_8_map (x : P) : P := 1 + L x
noncomputable abbrev ParallelogramParametrization := @exercise_10_8_map
local notation "T" => exercise_10_8_map

theorem exercise_10_8_coords (x : P) :
    T x 0 = 1 + (2 * x 0 + x 1) ∧ T x 1 = 1 + (x 0 + 3 * x 1) := by
  simp [exercise_10_8_map,exercise_10_8_linear,Matrix.mulVec, dotProduct,Fin.sum_univ_two]
noncomputable abbrev ParallelogramCoordinates := @exercise_10_8_coords

theorem exercise_10_8_vertices :
    T ![0,0] = ![1,1] ∧ T ![1,0] = ![3,2] ∧ T ![1,1] = ![4,5] ∧ T ![0,1] = ![2,4] := by
  refine ⟨?_,?_,?_,?_⟩ <;> funext i <;> fin_cases i <;>
    norm_num [fun x => (exercise_10_8_coords x).1,fun x => (exercise_10_8_coords x).2]
noncomputable abbrev ParallelogramVertices := @exercise_10_8_vertices

theorem exercise_10_8_det : (L).det = 5 := by
  rw [← LinearMap.det_toMatrix']
  norm_num [exercise_10_8_linear,Matrix.det_fin_two]
noncomputable abbrev ParallelogramJacobian := @exercise_10_8_det

theorem exercise_10_8 :
    (∫ x in T '' Icc (0 : P) 1, exp (x 0 - x 1)) =
      5 * (exp 1 - 1) * (1 - exp (-2)) / 2 := by
  have d (x : P) : HasFDerivAt T (L).toContinuousLinearMap x :=
    (L).toContinuousLinearMap.hasFDerivAt.const_add 1
  have j : Function.Injective T := by
    intro x y h
    have a := congrFun h 0
    have b := congrFun h 1
    rw [(exercise_10_8_coords _).1,(exercise_10_8_coords _).1] at a
    rw [(exercise_10_8_coords _).2,(exercise_10_8_coords _).2] at b
    funext i; fin_cases i <;> simp <;> linarith
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_Icc
    (f' := fun _ => (L).toContinuousLinearMap) (fun x _ => (d x).hasFDerivWithinAt) j.injOn]
  have e (x : P) : |(L).det| • exp (T x 0 - T x 1) = 5 * exp (x 0) * exp (-2 * x 1) := by
    rw [exercise_10_8_det,abs_of_pos (by norm_num),smul_eq_mul,mul_assoc,← exp_add,
      (exercise_10_8_coords x).1,(exercise_10_8_coords x).2]
    ring_nf
  change (∫ x in Icc (0 : P) 1, |(L).det| • exp (T x 0 - T x 1)) = _
  simp_rw [e]
  have C : Continuous (fun x : P => 5 * exp (x 0) * exp (-2 * x 1)) := by fun_prop
  rw [definition_10_3_cell (C.continuousOn.integrableOn_compact isCompact_Icc) 0]
  simp [definition_10_1_iterated,List.finRange_succ,definition_10_1_slice,
    integral_const_mul,integral_mul_const,-neg_mul]
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left exp (by norm_num : (-2:ℝ) ≠ 0)]
  simp [integral_exp]
  ring
noncomputable abbrev ParallelogramIntegral := @exercise_10_8

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
