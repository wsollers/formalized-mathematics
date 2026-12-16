import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open Function
local notation "R" n:max => Fin n → ℝ
variable {n : ℕ} {x : R n} {g : (R n) → ℝ}

def definition_10_5 (i : Fin n) (g : (R n) → ℝ) (x : R n) := update x i (g x)
noncomputable abbrev PrimitiveMapping := @definition_10_5
local notation "G" => definition_10_5
local notation "e" i:max => (Pi.single i (1:ℝ))

theorem definition_10_5_displacement (i : Fin n) (g : (R n) → ℝ) (x : R n) :
    G i g x = x + (g x - x i) • e i := by
  funext j
  by_cases h : j = i
  · subst j; simp [definition_10_5]
  simp [definition_10_5,h,Pi.single_apply,Ne.symm h]
noncomputable abbrev PrimitiveDisplacement := @definition_10_5_displacement

theorem definition_10_5_sum (i : Fin n) (g : (R n) → ℝ) (x : R n) :
    G i g x = (∑ j ∈ Finset.univ.erase i, x j • e j) + g x • e i := by
  have H : (∑ j, x j • e j) = x := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at H
  rw [definition_10_5_displacement,sub_smul]
  conv_lhs => lhs; rw [← H]
  abel
noncomputable abbrev PrimitiveBasisFormula := @definition_10_5_sum

theorem definition_10_5_derivative (i : Fin n) (h : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (G i g) x ∧ ∀ v,
    fderiv ℝ (G i g) x v = update v i (fderiv ℝ g x v) := by
  let p : (R n) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have d := (hasFDerivAt_id (𝕜 := ℝ) (x := x)).add
    ((h.hasFDerivAt.sub (p.hasFDerivAt (x := x))).smul_const (e i))
  rw [show G i g = fun y => y + (g y - y i) • e i from funext (definition_10_5_displacement i g)]
  have H : HasFDerivAt (fun y => y + (g y - y i) • e i)
      ((ContinuousLinearMap.id ℝ (R n)) + (fderiv ℝ g x - p).smulRight (e i)) x := d
  refine ⟨H.differentiableAt, fun v => ?_⟩
  rw [H.fderiv]
  exact (definition_10_5_displacement i (fderiv ℝ g x) v).symm
noncomputable abbrev PrimitiveDifferential := @definition_10_5_derivative

theorem definition_10_5_matrix (i : Fin n) (h : DifferentiableAt ℝ g x) :
    LinearMap.toMatrix' (fderiv ℝ (G i g) x).toLinearMap =
      (1 : Matrix (Fin n) (Fin n) ℝ).updateRow i (fun j => lineDeriv ℝ g x (e j)) := by
  ext u v
  rw [LinearMap.toMatrix'_apply]
  change fderiv ℝ (G i g) x (e v) u = _
  rw [(definition_10_5_derivative i h).2]
  by_cases k : u = i
  · subst u
    simp [(h.hasFDerivAt.hasLineDerivAt (e v)).lineDeriv]
  simp [k,Matrix.updateRow,Matrix.one_apply,Pi.single_apply,eq_comm]
noncomputable abbrev PrimitiveMatrixRow := @definition_10_5_matrix

theorem definition_10_5_jacobian (i : Fin n) (h : DifferentiableAt ℝ g x) :
    LinearMap.det (fderiv ℝ (G i g) x).toLinearMap = lineDeriv ℝ g x (e i) := by
  rw [← LinearMap.det_toMatrix', definition_10_5_matrix i h,← Matrix.cramer_transpose_apply,
    Matrix.transpose_one, Matrix.cramer_one]
  rfl
noncomputable abbrev PrimitiveJacobian := @definition_10_5_jacobian

theorem definition_10_5_invertible (i : Fin n) (h : DifferentiableAt ℝ g x) :
    Function.Bijective (fderiv ℝ (G i g) x) ↔ lineDeriv ℝ g x (e i) ≠ 0 := by
  let L := (fderiv ℝ (G i g) x).toLinearMap
  change Function.Bijective L ↔ _
  rw [← definition_10_5_jacobian i h,ne_eq,LinearMap.det_eq_zero_iff_ker_ne_bot,
    ne_eq,not_not,LinearMap.ker_eq_bot]
  exact ⟨fun b => b.1,fun k => ⟨k,LinearMap.injective_iff_surjective.mp k⟩⟩
noncomputable abbrev PrimitiveInvertibility := @definition_10_5_invertible

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
