import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Group

noncomputable section
namespace Gallian.ContemporaryAbstractAlgebra.Chapter02
variable {G : Type*} [Group G]

abbrev p055_l16 (A : Type*) := A → A → A
abbrev BinaryOperation := @p055_l16

abbrev p056_l07 (A : Type*) := Group A
abbrev GroupStructure := @p056_l07

theorem p056_l22 (a b : G) (h : a * b = 1) : b * a = 1 := by
  rw [eq_inv_of_mul_eq_one_right h, inv_mul_cancel]
abbrev InverseSymmetry := @p056_l22

abbrev p056_l23 (A : Type*) [Group A] := IsMulCommutative A
abbrev CommutativeGroup := @p056_l23

theorem example_2_1 : Nonempty (AddGroup ℤ) := ⟨inferInstance⟩
abbrev IntegerAddition := @example_2_1

theorem example_2_2 : ¬ ∃ b : ℤ, 5 * b = 1 := by omega
abbrev FiveHasNoIntegerInverse := @example_2_2

theorem example_2_7 (n : ℕ) (_hn : 1 ≤ n) : Nonempty (AddGroup (ZMod n)) ∧
    ∀ a : ZMod n, a + ((n : ZMod n) - a) = 0 := by
  exact ⟨⟨inferInstance⟩, fun a => by simp⟩
abbrev AdditiveResidueGroup := @example_2_7

theorem example_2_13 : ∃ a b c : ℤ, a - b - c ≠ a - (b - c) :=
  ⟨0, 0, 1, by decide⟩
abbrev SubtractionNotAssociative := @example_2_13

theorem theorem_2_1 (e f : G) (he : ∀ x, e * x = x) (hf : ∀ x, x * f = x) : e = f :=
  (hf e).symm.trans (he f)
abbrev UniqueIdentity := @theorem_2_1

theorem theorem_2_2 (a b c : G) :
    (b * a = c * a → b = c) ∧ (a * b = a * c → b = c) :=
  ⟨fun h => mul_right_cancel h, fun h => mul_left_cancel h⟩
abbrev TwoSidedCancellation := @theorem_2_2

theorem theorem_2_3 (a : G) : ∃! b : G, a * b = 1 ∧ b * a = 1 :=
  ⟨a⁻¹, ⟨mul_inv_cancel a, inv_mul_cancel a⟩, fun _ h => eq_inv_of_mul_eq_one_right h.1⟩
abbrev UniqueInverse := @theorem_2_3

theorem p064_l27 (a : G) (m n : ℤ) :
    a ^ m * a ^ n = a ^ (m + n) ∧ (a ^ m) ^ n = a ^ (m * n) :=
  ⟨(zpow_add a m n).symm, (zpow_mul a m n).symm⟩
abbrev IntegerExponentRules := @p064_l27

theorem theorem_2_4 (a b : G) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := mul_inv_rev a b
abbrev ReverseInverseProduct := @theorem_2_4

theorem exercise_2_2 : ∃ a b c : ℤ, a - b - c ≠ a - (b - c) := example_2_13
abbrev SubtractionWitness := @exercise_2_2

theorem exercise_2_14 (h : ∀ a b c : G, a * b = c * a → b = c) (a b : G) : a * b = b * a :=
  h a (b * a) (a * b) (mul_assoc a b a).symm |>.symm
abbrev CrossCancellationForcesCommutativity := @exercise_2_14

theorem exercise_2_17 :
    (∀ a b : G, a * b = b * a) ↔ ∀ a b : G, (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  constructor
  · intro h a b
    rw [mul_inv_rev, h b⁻¹ a⁻¹]
  · intro h a b
    apply inv_injective
    rw [h a b, mul_inv_rev]
abbrev InversePreservesProductsExactlyWhenAbelian := @exercise_2_17

theorem exercise_2_18 (a : G) : (a⁻¹)⁻¹ = a := inv_inv a
abbrev InverseInvolution := @exercise_2_18

theorem exercise_2_19 (a b : G) (n : ℤ) : (a⁻¹ * b * a) ^ n = a⁻¹ * b ^ n * a := by
  simpa only [inv_inv] using (conj_zpow (a := a⁻¹) (b := b) (i := n))
abbrev PowersOfConjugates := @exercise_2_19

theorem exercise_2_26 (a b : G) (h : (a * b)^2 = a^2 * b^2) : a * b = b * a := by
  simp only [pow_two, mul_assoc] at h
  have he : b * (a * b) = a * (b * b) := mul_left_cancel h
  simp only [← mul_assoc] at he
  exact (mul_right_cancel he).symm
abbrev SquareLawForcesCommutation := @exercise_2_26

theorem exercise_2_27 (a b c x : G) :
    (a * x * b = c ↔ x = a⁻¹ * c * b⁻¹) ∧ (a⁻¹ * x * a = c ↔ x = a * c * a⁻¹) := by
  constructor <;> constructor <;> intro h
  · subst c; group
  · subst x; group
  · subst c; group
  · subst x; group
abbrev TwoSidedLinearEquations := @exercise_2_27

end Gallian.ContemporaryAbstractAlgebra.Chapter02
