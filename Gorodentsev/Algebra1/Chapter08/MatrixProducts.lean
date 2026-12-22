import Mathlib.Data.Matrix.Mul

noncomputable section
namespace Gorodentsev.Algebra1.Chapter08

theorem exercise_8_1 {A : Type*} [NonUnitalRing A] (e d : A) (he : ∀ x, e * x = x)
    (hd : ∀ x, x * d = x) (a : A) : e = d ∧ 0 * a = 0 :=
  ⟨(hd e).symm.trans (he d), zero_mul a⟩
abbrev UnitAndAbsorption := @exercise_8_1

theorem p192_l54 {K m n r : Type*} [Field K] [Fintype r] (A : Matrix m r K) (B : Matrix r n K)
    (i : m) (j : n) : (A * B) i j = ∑ k, A i k * B k j := by rw [Matrix.mul_apply]
abbrev MatrixEntry := @p192_l54

theorem exercise_8_5 {K m n r : Type*} [Field K] [Fintype r] (A : Matrix m r K) (B : Matrix r n K) :
    (A * B).transpose = B.transpose * A.transpose := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
abbrev TransposeProduct := @exercise_8_5

theorem p208_l23 {K n : Type*} [Field K] [Fintype n] [DecidableEq n] {A B : Matrix n n K}
    (hA : IsUnit A) (hB : IsUnit B) : IsUnit (A * B) := hA.mul hB
abbrev InvertibleProduct := @p208_l23

theorem exercise_8_16 {R : Type*} [NonUnitalRing R] (a e d : R) (he : ∀ x, e * x = x)
    (hd : ∀ x, x * d = x) : 0 * a = 0 ∧ e = d := (exercise_8_1 e d he hd a).symm
abbrev RingWithoutUnit := @exercise_8_16

theorem exercise_8_17 {R m n r s : Type*} [NonUnitalRing R] [Fintype n] [Fintype r]
    (A A' : Matrix m n R) (B B' : Matrix n r R) (C : Matrix r s R) :
    (A * B) * C = A * (B * C) ∧ A * (B + B') = A * B + A * B' ∧
    (A + A') * B = A * B + A' * B :=
  ⟨Matrix.mul_assoc A B C, Matrix.mul_add A B B', Matrix.add_mul A A' B⟩
abbrev MatrixRingLaws := @exercise_8_17

end Gorodentsev.Algebra1.Chapter08
