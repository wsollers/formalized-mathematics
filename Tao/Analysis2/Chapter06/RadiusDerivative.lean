import Tao.Analysis2.Chapter06.GradientPair
import Tao.Analysis2.Chapter06.CurveChainRule
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Exercise 6.4.5, PDF 144. Apply the several variable chain
rule to squared distance, then differentiate its square root
at a point of positive radius. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set

def squaredRadius (z : RowVector 3) := z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2

theorem squaredRadiusFormula (z : RowVector 3) : squaredRadius z = ‖z‖^2 := by
  rw [p133_l33,Real.sq_sqrt (by positivity)]
  simp [squaredRadius,Fin.sum_univ_succ,add_assoc]

theorem squaredRadiusGradient (z : RowVector 3) :
    HasGradient univ squaredRadius z ((2:ℝ) • z) := by
  apply gradientByPartials (G := fun y => (2:ℝ) • y) (F := univ) (by simp)
  · intro y _ j
    have h := (((coordinateAlongLine y j 0).pow 2).add
      ((coordinateAlongLine y j 1).pow 2)).add ((coordinateAlongLine y j 2).pow 2)
    fin_cases j <;> simpa [squaredRadius] using! h
  · intro j
    fun_prop

theorem exercise_6_4_5 {γ : ℝ → RowVector 3} {w : RowVector 3} {t : ℝ}
    (hd : HasDerivAt γ w t) (hr : ‖γ t‖ ≠ 0) :
    HasDerivAt (fun s => ‖γ s‖) (rowDot w (γ t) / ‖γ t‖) t := by
  have h : HasDerivAt (scalarMap squaredRadius ∘ γ)
      (gradientAction ((2:ℝ) • γ t) w) t :=
    curveChainRule (squaredRadiusGradient (γ t)) hd
  have ht : HasDerivAt (fun s => ‖γ s‖^2) (2 * rowDot w (γ t)) t := by
    have he : rowDot w ((2:ℝ) • γ t) = 2 * rowDot w (γ t) := by
      rw [rowDot,rowDot,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [PiLp.smul_apply,smul_eq_mul]
      ring
    simpa [Function.comp_def,scalarMap,squaredRadiusFormula,gradientAction,oneRow,he] using
      rowDerivative.mp h 0
  have hs := ht.sqrt (pow_ne_zero 2 hr)
  simpa only [Real.sqrt_sq (norm_nonneg _),mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] using hs

abbrev RadiusDerivative := @exercise_6_4_5

end

end Tao.Analysis2.Chapter06
