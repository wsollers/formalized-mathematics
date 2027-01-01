import Mathlib.Analysis.Complex.Angle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Sequences

/-! Supporting results for this book, which imports nothing from the source. The proofs were
carried over from Lebl.GuideToCultivatingComplexAnalysis, modules Chapter01.Polar,
Chapter01.Matrices. -/

noncomputable section
namespace Lebl.BasicAnalysis2.Background.PlaneMaps

section
open Complex Set InnerProductGeometry
open scoped ComplexConjugate Real Topology

def polar (r t : ℝ) : ℂ := r * exp (t * I)

theorem polarDecomposition (z : ℂ) : polar ‖z‖ z.arg = z ∧
    ‖z‖ * Real.cos z.arg = z.re ∧ ‖z‖ * Real.sin z.arg = z.im :=
  ⟨norm_mul_exp_arg_mul_I z, norm_mul_cos_arg z, norm_mul_sin_arg z⟩

def Arguments (z : ℂ) : Set ℝ := {t | z ≠ 0 ∧ polar ‖z‖ t = z}

def turn (k : ℤ) : ℂ := k * (2 * π * I)

theorem splitExponent (z : ℂ) : exp z = polar (Real.exp z.re) z.im := by
  rw [polar, ofReal_exp, ← exp_add, re_add_im]

end

section
open Complex Matrix
open scoped ComplexConjugate

theorem splitRealLinearOperator (L : ℂ →ₗ[ℝ] ℂ) :
    ∃ ξ ζ : ℂ, ∀ z, L z = ξ * z + ζ * conj z := by
  refine ⟨(L 1 - I * L I)/2, (L 1 + I * L I)/2, fun z => ?_⟩
  have e : z = z.re • (1 : ℂ) + z.im • I := by simp [real_smul, re_add_im]
  calc
    L z = L (z.re • (1 : ℂ) + z.im • I) := congrArg L e
    _ = _ := by
      rw [map_add, map_smul, map_smul, real_smul, real_smul, re_eq_add_conj, im_eq_sub_conj]
      simp only [div_eq_mul_inv, _root_.mul_inv_rev, inv_I]
      ring

end

end Lebl.BasicAnalysis2.Background.PlaneMaps
