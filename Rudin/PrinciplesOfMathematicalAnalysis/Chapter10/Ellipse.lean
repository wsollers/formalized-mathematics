import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.LineForms
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Real
open scoped Real
local notation "R" n:max => Fin n → ℝ
variable {a b : ℝ}

theorem helper_angle {x y : ℝ} (h : x^2 + y^2 = 1) :
    ∃ t ∈ Icc (0:ℝ) (2*π), cos t = x ∧ sin t = y := by
  have l : -1 ≤ x := by nlinarith [sq_nonneg y]
  have u : x ≤ 1 := by nlinarith [sq_nonneg y]
  have c := cos_arccos l u
  have s : sin (arccos x) = |y| := by
    rw [sin_arccos,show 1 - x^2 = y^2 by linarith,sqrt_sq_eq_abs]
  have i := arccos_nonneg x
  have j := arccos_le_pi x
  rcases le_total 0 y with b|b
  · exact ⟨_,⟨i,by linarith [pi_pos]⟩,c,by rw [s,abs_of_nonneg b]⟩
  exact ⟨2*π-arccos x,⟨by linarith [pi_pos],by linarith⟩,
    by rw [cos_two_pi_sub,c],by rw [sin_two_pi_sub,s,abs_of_nonpos b,neg_neg]⟩
noncomputable abbrev UnitCircleAngle := @helper_angle

def example_10_12_b (a b t : ℝ) : R 2 := ![a*cos t,b*sin t]
noncomputable abbrev EllipseParametrization := @example_10_12_b

theorem example_10_12_ellipse (ha : 0 < a) (hb : 0 < b) :
    example_10_12_b a b (2*π) = example_10_12_b a b 0 ∧
    example_10_12_b a b '' Icc 0 (2*π) =
      {x : R 2 | (x 0 / a)^2 + (x 1 / b)^2 = 1} := by
  refine ⟨by simp [example_10_12_b],?_⟩
  ext x
  constructor
  · rintro ⟨t,_,rfl⟩
    simp [example_10_12_b,ha.ne',hb.ne',cos_sq_add_sin_sq]
  intro h
  obtain ⟨t,u,c,s⟩ := helper_angle (x := x 0/a) (y := x 1/b) h
  refine ⟨t,u,?_⟩
  funext j
  fin_cases j <;> simp [example_10_12_b,c,s] <;> field_simp
noncomputable abbrev ClosedEllipse := @example_10_12_ellipse

theorem helper_ellipse_line (i j : Fin 2) (a b : ℝ) :
    definition_10_11_integral (fun I x => if I 0 = j then x i else 0)
      ((fun u : R 1 => u 0) ⁻¹' Icc 0 (2*π)) (fun u => example_10_12_b a b (u 0)) =
    ∫ t in (0:ℝ)..2*π, example_10_12_b a b t i *
      deriv (fun s => example_10_12_b a b s j) t := by
  rw [definition_10_11_line _ (by positivity)]
  · simp
  intro t _ k
  fin_cases k <;> simp [example_10_12_b] <;> fun_prop
noncomputable abbrev EllipseLineReduction := @helper_ellipse_line

theorem example_10_12_xy (a b : ℝ) :
    definition_10_11_integral (fun I x => if I 0 = 1 then x 0 else 0)
      ((fun u : R 1 => u 0) ⁻¹' Icc 0 (2*π)) (fun u => example_10_12_b a b (u 0)) = π*a*b := by
  rw [helper_ellipse_line]
  have h (t : ℝ) : example_10_12_b a b t 0 * deriv (fun s => example_10_12_b a b s 1) t =
      (a*b)*cos t ^ 2 := by
    change a*cos t * deriv (fun s => b*sin s) t = _
    rw [((hasDerivAt_sin t).const_mul b).deriv]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul,integral_cos_sq]
  simp
  <;> ring
noncomputable abbrev EllipsePositiveIntegral := @example_10_12_xy

theorem example_10_12_yx (a b : ℝ) :
    definition_10_11_integral (fun I x => if I 0 = 0 then x 1 else 0)
      ((fun u : R 1 => u 0) ⁻¹' Icc 0 (2*π)) (fun u => example_10_12_b a b (u 0)) = -(π*a*b) := by
  rw [helper_ellipse_line]
  have h (t : ℝ) : example_10_12_b a b t 1 * deriv (fun s => example_10_12_b a b s 0) t =
      -(a*b)*sin t ^ 2 := by
    change b*sin t * deriv (fun s => a*cos s) t = _
    rw [((hasDerivAt_cos t).const_mul a).deriv]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul,integral_sin_sq]
  simp
  <;> ring
noncomputable abbrev EllipseNegativeIntegral := @example_10_12_yx

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
