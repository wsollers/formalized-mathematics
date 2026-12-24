import Tao.Analysis2.Chapter06.GradientPair
import Mathlib.Analysis.Complex.Basic

/-! Supplied argument for Remark 6.6.5 (PDF 147).
Use two stereographic coordinate systems on the unit sphere,
distinguished by the sign of their third coordinate. Express
a tangent vector as a complex number in either system. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

def unitTwoSphere := {x : RowVector 3 | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1}

def tangentAt (x v : RowVector 3) := x 0 * v 0 + x 1 * v 1 + x 2 * v 2 = 0

def poleChart (s : ℝ) (hs : s^2 = 1) (z : ℂ) : ↥unitTwoSphere :=
  ⟨!₂[2*z.re/(1+‖z‖^2),2*z.im/(1+‖z‖^2),s*(1-‖z‖^2)/(1+‖z‖^2)],by
    have hp : 0 < 1+‖z‖^2 := by positivity
    simp [unitTwoSphere]
    field_simp
    linear_combination (1-‖z‖^2)^2 * hs - 4 * Complex.sq_norm_sub_sq_re z⟩

theorem poleChartContinuous (s : ℝ) (hs : s^2 = 1) : Continuous (poleChart s hs) := by
  apply Continuous.subtype_mk
  apply rowContinuous
  intro i
  fin_cases i <;> simp <;> fun_prop (disch := intro; positivity)

theorem poleChartEquator {z : ℂ} (hz : ‖z‖ = 1) :
    (poleChart 1 (by norm_num) z).val = !₂[z.re,z.im,0] ∧
    (poleChart (-1) (by norm_num) z).val = !₂[z.re,z.im,0] := by
  constructor <;> ext i <;> fin_cases i <;> norm_num [poleChart,hz]

def tangentNumber (s : ℝ) (z : ℂ) (v : RowVector 3) : ℂ :=
  (v 0 : ℂ) + v 1 * Complex.I - z * ↑(s * v 2)

theorem tangentNumberNonzero (s : ℝ) (hs : s^2 = 1) (z : ℂ) (v : RowVector 3)
    (ht : tangentAt (poleChart s hs z).val v) (hv : v ≠ 0) :
    tangentNumber s z v ≠ 0 := by
  intro he
  have ha := congrArg Complex.re he
  have hb := congrArg Complex.im he
  simp [tangentNumber] at ha hb
  have hp : 0 < 1+‖z‖^2 := by positivity
  have hsn : s ≠ 0 := by intro h; simp [h] at hs
  simp [tangentAt,poleChart] at ht
  field_simp at ht
  have hu : s * v 2 * (1+‖z‖^2) = 0 := by
    linear_combination ht - 2*z.re * ha - 2*z.im * hb +
      2*s*v 2 * Complex.sq_norm_sub_sq_re z
  have hc := (mul_eq_zero.mp ((mul_eq_zero.mp hu).resolve_right hp.ne')).resolve_left hsn
  apply hv
  ext i
  fin_cases i <;> simp [hc] at * <;> assumption

def chartField (T : ↥unitTwoSphere → RowVector 3) (s : ℝ) (hs : s^2 = 1) (z : ℂ) :=
  tangentNumber s z (T (poleChart s hs z))

theorem chartFieldContinuous {T : ↥unitTwoSphere → RowVector 3} (hc : Continuous T)
    (s : ℝ) (hs : s^2 = 1) : Continuous (chartField T s hs) := by
  have hp := poleChartContinuous s hs
  unfold chartField tangentNumber
  fun_prop

end

end Tao.Analysis2.Chapter06
