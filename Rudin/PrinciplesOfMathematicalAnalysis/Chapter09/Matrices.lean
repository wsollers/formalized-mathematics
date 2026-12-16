import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.Operators
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

open Module Submodule
variable {X Y Z : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup Z] [Module ℝ Z] {ι : Type*} [Fintype ι]

variable {κ τ : Type*} [Fintype κ] [Fintype τ] [DecidableEq ι] [DecidableEq κ]
  (b : Basis ι ℝ X) (d : Basis κ ℝ Y) (e : Basis τ ℝ Z)
open scoped Matrix

theorem matrices_9_9 (A : X →ₗ[ℝ] Y) (j : ι) :
    A (b j) = ∑ i, LinearMap.toMatrix b d A i j • d i := by
  simp only [LinearMap.toMatrix_apply, d.sum_repr]
noncomputable abbrev MatrixColumns := @matrices_9_9

theorem matrices_9_9_range (A : X →ₗ[ℝ] Y) :
    LinearMap.range A = span ℝ (range (fun j => A (b j))) := by
  rw [show range (fun j => A (b j)) = A '' range b from Set.range_comp A b, ← Submodule.map_span, b.span_eq, Submodule.map_top]
noncomputable abbrev ColumnSpan := @matrices_9_9_range

theorem matrices_9_9_action (A : X →ₗ[ℝ] Y) (x : X) :
    A x = ∑ i, (∑ j, LinearMap.toMatrix b d A i j * b.repr x j) • d i := by
  have h := LinearMap.toMatrix_mulVec_repr b d A x
  conv_lhs => rw [← d.sum_repr (A x)]
  exact Finset.sum_congr rfl fun i _ => congrArg (· • d i) (congrFun h i).symm
noncomputable abbrev CoordinateAction := @matrices_9_9_action

theorem matrices_9_9_bijective :
    Function.Bijective (LinearMap.toMatrix b d : (X →ₗ[ℝ] Y) → Matrix κ ι ℝ) :=
  (LinearMap.toMatrix b d).bijective
noncomputable abbrev MatrixCorrespondence := @matrices_9_9_bijective

theorem matrices_9_9_product (A : X →ₗ[ℝ] Y) (B : Y →ₗ[ℝ] Z) (i : τ) (j : ι) :
    LinearMap.toMatrix b e (B.comp A) i j =
      ∑ k, LinearMap.toMatrix d e B i k * LinearMap.toMatrix b d A k j := by
  rw [LinearMap.toMatrix_comp b d e, Matrix.mul_apply]
noncomputable abbrev MatrixComposition := @matrices_9_9_product

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
