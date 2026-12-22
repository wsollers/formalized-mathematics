import Mathlib.Algebra.Lie.Basic
import Mathlib.Tactic.Abel

noncomputable section
namespace Dieudonne.TreatiseOnAnalysis3.Appendix
variable {A : Type*} [NonUnitalNonAssocRing A]

/-- A.18.2 · The product rule for a given additive operator; no associativity assumed. -/
def p390_l28 (d : A →+ A) : Prop := ∀ x y, d (x * y) = d x * y + x * d y
abbrev LeibnizRule := @p390_l28

/-- A.18.2.2 · In an associative ring a commutator differentiates products. -/
theorem p391_l04 {B : Type*} [Ring B] (a x y : B) :
    a * (x * y) - x * y * a = (a * x - x * a) * y + x * (a * y - y * a) := by
  rw [sub_mul, mul_sub, mul_assoc, mul_assoc, mul_assoc]
  abel
abbrev InnerDerivation := @p391_l04

/-- A.18.2.4 · The product rule forces vanishing on a unit. -/
theorem p391_l21 {B : Type*} [NonAssocRing B] {d : B →+ B} (h : LeibnizRule d) : d 1 = 0 := by
  have he : d 1 = d 1 + d 1 := by simpa only [mul_one, one_mul] using h 1 1
  exact add_left_cancel (he.symm.trans (add_zero _).symm)
abbrev DerivationKillsUnit := @p391_l21

/-- A.18.3 · The commutator of product-rule operators again satisfies the product rule. -/
theorem p391_l25 {d e : A →+ A} (hd : LeibnizRule d) (he : LeibnizRule e) :
    LeibnizRule (d.comp e - e.comp d) := by
  intro x y
  change d (e (x * y)) - e (d (x * y)) =
    (d (e x) - e (d x)) * y + x * (d (e y) - e (d y))
  rw [he x y, hd x y, map_add, map_add, hd (e x) y, hd x (e y), he (d x) y, he x (d y), sub_mul, mul_sub]
  abel
abbrev DerivationCommutator := @p391_l25

variable {L : Type*} [LieRing L]

/-- A.19.1 · Alternating bracket. -/
theorem p393_l26 (x : L) : ⁅x, x⁆ = 0 := lie_self x
abbrev LieAlternation := @p393_l26

/-- A.19.2 · Cyclic Jacobi identity. -/
theorem p393_l28 (x y z : L) : ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆ = 0 := lie_jacobi x y z
abbrev LieJacobi := @p393_l28

/-- A.19.3 · The bracket changes sign under interchange. -/
theorem p393_l31 (x y : L) : -⁅y, x⁆ = ⁅x, y⁆ := lie_skew x y
abbrev LieSkew := @p393_l31

/-- A.19 · The adjoint action differentiates brackets. -/
theorem p394_l39 (x y z : L) : ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆ := leibniz_lie x y z
abbrev AdjointDerivation := @p394_l39

/-- A.19 · A Lie algebra is commutative precisely when all brackets vanish. -/
def p395_l13 (L : Type*) [LieRing L] : Prop := ∀ x y : L, ⁅x, y⁆ = 0
abbrev CommutativeLieAlgebra := @p395_l13

end Dieudonne.TreatiseOnAnalysis3.Appendix
