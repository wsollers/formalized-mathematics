import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.GroupTheory.Perm.Sign

noncomputable section
open Polynomial
namespace Gorodentsev.Algebra1.Chapter09

theorem exercise_9_3 {n : Type*} [Fintype n] [DecidableEq n] (σ : Equiv.Perm n) :
    Equiv.Perm.sign σ⁻¹ = Equiv.Perm.sign σ := Equiv.Perm.sign_inv σ
abbrev ParityOfInverse := @exercise_9_3

theorem exercise_9_4 {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] :
    (1 : Matrix n n R).det = 1 := Matrix.det_one
abbrev IdentityDeterminant := @exercise_9_4

theorem p228_l26 {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] (A : Matrix n n R) :
    A.transpose.det = A.det := Matrix.det_transpose A
abbrev TransposeDeterminant := @p228_l26

theorem proposition_9_2 {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] (A B : Matrix n n R) :
    (A * B).det = A.det * B.det := Matrix.det_mul A B
abbrev ProductDeterminant := @proposition_9_2

theorem corollary_9_4 {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] (A B : Matrix n n R) :
    (A * B).det = (B * A).det := by
  rw [proposition_9_2, proposition_9_2, mul_comm]
abbrev ReverseProductDeterminant := @corollary_9_4

theorem p237_l15 {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] (A : Matrix n n R) :
    A * A.adjugate = A.det • (1 : Matrix n n R) ∧ A.adjugate * A = A.det • (1 : Matrix n n R) :=
  ⟨Matrix.mul_adjugate A, Matrix.adjugate_mul A⟩
abbrev AdjugateProducts := @p237_l15

theorem proposition_9_3 {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] (A : Matrix n n R) :
    (IsUnit A ↔ IsUnit A.det) ∧ (∀ h : IsUnit A.det, A⁻¹ = (↑h.unit⁻¹ : R) • A.adjugate) :=
  ⟨Matrix.isUnit_iff_isUnit_det A, Matrix.nonsing_inv_apply A⟩
abbrev InverseByAdjugate := @proposition_9_3

theorem theorem_9_2 {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] (A : Matrix n n R) :
    aeval A A.charpoly = 0 := Matrix.aeval_self_charpoly A
abbrev CayleyHamilton := @theorem_9_2

end Gorodentsev.Algebra1.Chapter09
