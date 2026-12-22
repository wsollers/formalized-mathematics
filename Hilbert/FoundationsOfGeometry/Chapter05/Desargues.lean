import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.GroupWithZero.Action.Units
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

namespace Hilbert.FoundationsOfGeometry.Chapter05

variable {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module D V]

theorem theorem_32_directions (ratio : D) (shift : V) (P Q : V) :
    (ratio • P + shift) - (ratio • Q + shift) = ratio • (P - Q) := by
  rw [smul_sub]
  abel
abbrev CorrespondingSidesScaleTogether := @theorem_32_directions

theorem theorem_32_center (ratio : D) (shift : V) :
    (∀ P : V, (ratio • P + shift) - P = shift) ∨
    ∃ center : V, ∀ P : V, (ratio • P + shift) - P = (ratio - 1) • (P - center) := by
  by_cases unit : ratio = 1
  · left
    intro P
    rw [unit, one_smul]
    abel
  · right
    refine ⟨(ratio - 1)⁻¹ • (-shift), fun P => ?_⟩
    rw [smul_sub, smul_inv_smul₀ (sub_ne_zero.mpr unit), sub_smul, one_smul]
    abel
abbrev TranslationOrCommonCenter := @theorem_32_center

theorem p068_l07 (e x y c : D) (throughOrigin : e * x = y) :
    e * (x + c) = y + e * c := by rw [mul_add, throughOrigin]
abbrev ShiftLineIntercept := @p068_l07

theorem p068_l12 (e x y c : D) (shifted : e * x = y + e * c) :
    e * x + (-1) * y + (-1) * e * c = 0 := by
  rw [shifted, neg_one_mul, neg_one_mul, neg_mul]
  abel
abbrev SignedLineEquation := @p068_l12

theorem p068_l17 (a b c x y : D) (nonvertical : b ≠ 0) :
    a * x + b * y + c = 0 ↔ y = b⁻¹ * (-(a * x + c)) := by
  constructor
  · intro equation
    have isolated : b * y = -(a * x + c) := by
      apply eq_neg_iff_add_eq_zero.mpr
      rw [← equation] -- replace zero by the given sum
      abel
    rw [← isolated, inv_mul_cancel_left₀ nonvertical]
  · intro solution
    rw [solution, mul_inv_cancel_left₀ nonvertical]
    abel
abbrev SolveWithLeftInverse := @p068_l17

theorem theorem_34_vertical (a c x : D) (nonzero : a ≠ 0) :
    a * x + c = 0 ↔ x = a⁻¹ * (-c) := by
  rw [← eq_neg_iff_add_eq_zero]
  constructor
  · intro equation
    rw [← equation, inv_mul_cancel_left₀ nonzero]
  · intro solution
    rw [solution, mul_inv_cancel_left₀ nonzero]
abbrev VerticalCoordinate := @theorem_34_vertical

def p070_l04 (u v w r x y z : D) : Prop :=
  (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) ∧ u*x + v*y + w*z + r = 0
abbrev OnPlane := @p070_l04

theorem p070_l07 (u v w r x y z scale : D) (nonzero : scale ≠ 0) :
    p070_l04 (scale*u) (scale*v) (scale*w) (scale*r) x y z ↔ p070_l04 u v w r x y z := by
  unfold p070_l04
  have factor : scale*u*x + scale*v*y + scale*w*z + scale*r =
      scale * (u*x + v*y + w*z + r) := by simp only [mul_add, mul_assoc]
  rw [factor]
  simp only [mul_eq_zero, nonzero, false_or]
abbrev LeftScalingPreservesPlane := @p070_l07

theorem p072_l08 (u v r x y : D) :
    p070_l04 u v 0 r x y 0 ↔ (u ≠ 0 ∨ v ≠ 0) ∧ u*x + v*y + r = 0 := by
  simp [p070_l04]
abbrev RecoverPlaneSection := @p072_l08

end Hilbert.FoundationsOfGeometry.Chapter05
