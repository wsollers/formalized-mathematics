import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
namespace Gallian.ContemporaryAbstractAlgebra.Chapter28

def p476_l05 {V : Type*} [AddCommGroup V] (T : AddSubgroup V) : Prop := Nonempty (T ≃+ ℤ)
abbrev RankOneTranslations := @p476_l05

def p476_l10 {V : Type*} [AddCommGroup V] (T : AddSubgroup V) : Prop := Nonempty (T ≃+ ℤ × ℤ)
abbrev RankTwoTranslations := @p476_l10

def p477_l03 (z : ℝ × ℝ) : ℝ × ℝ := (z.1 + 1, z.2)
abbrev HorizontalShift := @p477_l03

def p478_l02 (z : ℝ × ℝ) : ℝ × ℝ := (z.1 + 1 / 2, -z.2)
abbrev Glide := @p478_l02

theorem p478_l06 (z : ℝ × ℝ) : p478_l02 (p478_l02 z) = p477_l03 z := by
  simp only [p478_l02, p477_l03, neg_neg, add_assoc]
  norm_num
abbrev GlideSquaredIsShift := @p478_l06

def p478_l08 (z : ℝ × ℝ) : ℝ × ℝ := (-z.1, z.2)
abbrev VerticalMirror := @p478_l08

theorem p478_l14 (z : ℝ × ℝ) : p478_l08 (p478_l08 z) = z ∧
    p477_l03 (p478_l08 (p477_l03 (p478_l08 z))) = z := by
  simp [p478_l08, p477_l03] <;> ring
abbrev DihedralReflectionIdentities := @p478_l14

def p479_l08 (z : ℝ × ℝ) : ℝ × ℝ := (z.1, -z.2)
abbrev HorizontalMirror := @p479_l08

theorem p479_l11 (z : ℝ × ℝ) : p477_l03 (p479_l08 z) = p479_l08 (p477_l03 z) := rfl
abbrev ShiftCommutesWithHorizontalMirror := @p479_l11

def p479_l10 : Multiplicative (ℤ × ZMod 2) →* Equiv.Perm (ℝ × ℝ) where
  toFun a := {
    toFun := fun z => (z.1 + a.toAdd.1, if a.toAdd.2 = 0 then z.2 else -z.2)
    invFun := fun z => (z.1 - a.toAdd.1, if a.toAdd.2 = 0 then z.2 else -z.2)
    left_inv := by intro x; by_cases h : a.toAdd.2 = 0 <;> simp [h]
    right_inv := by intro x; by_cases h : a.toAdd.2 = 0 <;> simp [h] }
  map_one' := by
    ext z <;> simp
  map_mul' := by
    intro a b
    have cases₂ : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    ext z <;> rcases cases₂ a.toAdd.2 with ha | ha <;>
      rcases cases₂ b.toAdd.2 with hb | hb <;>
      simp [ha, hb, show (1 : ZMod 2) + 1 = 0 by decide, add_assoc, add_comm, add_left_comm]
abbrev SixthPatternAction := @p479_l10

theorem exercise_28_1  : Nonempty (p479_l10.range ≃* Multiplicative (ℤ × ZMod 2)) := by
  have hi : Function.Injective p479_l10 := by
    intro a b he
    have h := congrArg (fun e : Equiv.Perm (ℝ × ℝ) => e (0, 1)) he
    change ((0 : ℝ) + a.toAdd.1, if a.toAdd.2 = 0 then (1 : ℝ) else -1) =
      ((0 : ℝ) + b.toAdd.1, if b.toAdd.2 = 0 then (1 : ℝ) else -1) at h
    apply Multiplicative.toAdd.injective
    apply Prod.ext
    · simpa using congrArg Prod.fst h
    · have cases₂ : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
      rcases cases₂ a.toAdd.2 with ha | ha <;> rcases cases₂ b.toAdd.2 with hb | hb <;>
        norm_num [ha, hb] at h <;> simp [ha, hb]
  exact ⟨(MonoidHom.ofInjective hi).symm⟩
abbrev SixthFriezeDirectProduct := @exercise_28_1

theorem p479_l21 (z : ℝ × ℝ) : p479_l08 (p478_l08 z) = -z := rfl
abbrev PerpendicularMirrorsGiveHalfTurn := @p479_l21

end Gallian.ContemporaryAbstractAlgebra.Chapter28
