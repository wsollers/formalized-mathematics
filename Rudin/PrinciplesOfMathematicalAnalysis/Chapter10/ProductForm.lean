import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.LineForms
import Mathlib.Analysis.Calculus.ContDiff.Deriv

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
variable {γ : ℝ → R 3}

def example_10_12_product (I : Fin 1 → Fin 3) (x : R 3) :=
  ![x 1,x 0,0] (I 0)
noncomputable abbrev ProductDifferential := @example_10_12_product

theorem example_10_12_a (h : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 γ t) :
    definition_10_11_integral example_10_12_product
      ((fun u : R 1 => u 0) ⁻¹' Icc 0 1) (fun u => γ (u 0)) =
        γ 1 0 * γ 1 1 - γ 0 0 * γ 0 1 := by
  have d (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (j : Fin 3) :=
    (contDiffAt_pi.mp (h t ht) j).differentiableAt one_ne_zero
  have c (j : Fin 3) : ContinuousOn (fun t => γ t j) (Icc (0:ℝ) 1) :=
    fun t ht => (d t ht j).continuousAt.continuousWithinAt
  have v (j : Fin 3) : ContinuousOn (deriv (fun t => γ t j)) (Icc (0:ℝ) 1) :=
    fun t ht => ((contDiffAt_pi.mp (h t ht) j).derivWithin
      (m := 0) (by simp)).continuousAt.continuousWithinAt
  rw [definition_10_11_line _ zero_le_one d]
  simp only [Fin.sum_univ_succ,example_10_12_product, Matrix.cons_val_zero,
    Matrix.cons_val_succ,Finset.univ_eq_empty,Finset.sum_empty,zero_mul,add_zero]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => γ t 0 * γ t 1)
  · rw [uIcc_of_le zero_le_one]
    intro t ht
    rw [mul_comm (γ t 1)]
    exact (d t ht 0).hasDerivAt.mul (d t ht 1).hasDerivAt
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  exact ((c 1).mul (v 0)).add ((c 0).mul (v 1))
noncomputable abbrev ProductLineForm := @example_10_12_a

theorem example_10_12_closed (h : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 γ t)
    (e : γ 1 = γ 0) :
    definition_10_11_integral example_10_12_product
      ((fun u : R 1 => u 0) ⁻¹' Icc 0 1) (fun u => γ (u 0)) = 0 := by
  rw [example_10_12_a h,e,sub_self]
noncomputable abbrev ClosedProductIntegral := @example_10_12_closed

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
