import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace Gorodentsev.Algebra1.Chapter16

abbrev p402_l12 (K V : Type*) [Field K] [AddCommGroup V] [Module K V] := LinearMap.BilinForm K V
abbrev BilinearForm := @p402_l12

theorem p402_l13 (B : LinearMap.BilinForm K V) (x y z w : V) :
    B (x + y) (z + w) = B x z + B x w + B y z + B y w := by
  rw [B.add_left, B.add_right, B.add_right, add_assoc (B x z + B x w)]
abbrev BilinearExpansion := @p402_l13

abbrev p402_l20 (B : LinearMap.BilinForm K V) : V →ₗ[K] Module.Dual K V := B.flip
abbrev RightCorrelation := @p402_l20

theorem p403_l04 (B : LinearMap.BilinForm K V) (u w : V) : RightCorrelation B w u = B u w := rfl
abbrev CorrelationEvaluation := @p403_l04

theorem p406_l15 (B : LinearMap.BilinForm K V) : B.flip.flip = B := by
  ext x y
  rfl
abbrev TransposeInvolution := @p406_l15

theorem exercise_16_9 {n : Type*} [Fintype n] [DecidableEq n] (h₂ : (2 : K) ≠ 0)
    (ho : Odd (Fintype.card n)) (A : Matrix n n K) (h : A.transpose = -A) : A.det = 0 := by
  have hd : A.det = -A.det := by
    calc
      A.det = A.transpose.det := (Matrix.det_transpose A).symm
      _ = -A.det := by rw [h, Matrix.det_neg, ho.neg_one_pow, neg_one_mul]
  have hz : 2 * A.det = 0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp hd
  exact (mul_eq_zero.mp hz).resolve_left h₂
abbrev OddSkewDeterminant := @exercise_16_9

end Gorodentsev.Algebra1.Chapter16
