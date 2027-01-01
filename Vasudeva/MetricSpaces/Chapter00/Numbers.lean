import Mathlib.Algebra.Order.CompleteField
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter00
open Set

abbrev p009_l12 := ℕ+
abbrev CountingNumbers := p009_l12

abbrev p009_l13 := ℤ
abbrev SignedIntegers := p009_l13

abbrev p009_l14 := ℚ
abbrev RationalNumbers := p009_l14

abbrev p009_l15 := ℝ
abbrev RealNumbers := p009_l15

abbrev p009_l16 := ℂ
abbrev ComplexNumbers := p009_l16

def p011_l27 (K : Type*) [Field K] [ConditionallyCompleteLinearOrder K]
    [IsStrictOrderedRing K] : K ≃+*o ℝ :=
  ConditionallyCompleteLinearOrderedField.inducedOrderRingIso K ℝ
abbrev CompleteFieldIdentification := @p011_l27

theorem p011_l31 (x y z : ℝ) :
    x + y = y + x ∧ (x + y) + z = x + (y + z) ∧ x + 0 = x ∧
    (∃ w, x + w = 0) ∧ x * y = y * x ∧ (x * y) * z = x * (y * z) ∧
    (1 : ℝ) ≠ 0 ∧ x * 1 = x ∧ (x ≠ 0 → ∃ w, x * w = 1) ∧
    x * (y + z) = x * y + x * z :=
  ⟨add_comm _ _, add_assoc _ _ _, add_zero _, ⟨-x, add_neg_cancel _⟩,
    mul_comm _ _, mul_assoc _ _ _, one_ne_zero, mul_one _,
    fun nonzero => ⟨x⁻¹, mul_inv_cancel₀ nonzero⟩, mul_add _ _ _⟩
abbrev RealFieldLaws := p011_l31

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem p012_l10 (x y : K) :
    (0 < x → 0 < y → 0 < x + y ∧ 0 < x * y) ∧
    (0 < x → ¬ 0 < -x) ∧ (x = 0 ∨ 0 < x ∨ 0 < -x) := by
  refine ⟨fun first second => ⟨add_pos first second, mul_pos first second⟩,
    fun positive => not_lt.mpr (neg_nonpos.mpr positive.le), ?_⟩
  rcases lt_trichotomy x 0 with negative | zero | positive
  · exact .inr (.inr (neg_pos.mpr negative))
  · exact .inl zero
  · exact .inr (.inl positive)
abbrev PositiveConeLaws := @p012_l10

theorem p012_l16 : IsStrictOrderedRing ℚ := inferInstance
abbrev RationalOrderExample := p012_l16

theorem p012_l18 (x y : K) : (x < y ↔ 0 < y - x) ∧ (x ≤ y ↔ x < y ∨ x = y) :=
  ⟨sub_pos.symm, le_iff_lt_or_eq⟩
abbrev OrderFromPositivity := @p012_l18

theorem p012_l20 (x : K) : |x| = if 0 ≤ x then x else -x := by
  split
  · exact abs_of_nonneg ‹0 ≤ x›
  · exact abs_of_neg (lt_of_not_ge ‹¬ 0 ≤ x›)
abbrev AbsoluteValueBySign := @p012_l20

theorem p012_l27 (x y : K) : |x + y| ≤ |x| + |y| := abs_add_le _ _
abbrev AbsoluteTriangle := @p012_l27

theorem p012_l30_counterexample :
    ¬ |(0 : ℝ) - 1| ≤ |(0 : ℝ) - 0| + |(0 : ℝ) - 0| := by norm_num
abbrev RepeatedEndpointFails := p012_l30_counterexample

-- Last term changed because of Errata Vasudeva-003.
theorem p012_l30_corrected (x y z : K) : |x - y| ≤ |x - z| + |z - y| := by
  simpa only [sub_add_sub_cancel] using abs_add_le (x - z) (z - y)
abbrev ThreePointTriangle := @p012_l30_corrected

theorem p012_l34 (S : Set ℝ) (M : ℝ) :
    (BddAbove S ↔ ∃ u, ∀ x ∈ S, x ≤ u) ∧ (BddBelow S ↔ ∃ l, ∀ x ∈ S, l ≤ x) ∧
    (IsLUB S M ↔ M ∈ upperBounds S ∧ ∀ u ∈ upperBounds S, M ≤ u) ∧
    (IsGLB S M ↔ M ∈ lowerBounds S ∧ ∀ l ∈ lowerBounds S, l ≤ M) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩
abbrev BoundsAndExtrema := p012_l34

theorem p013_l02 {S : Set ℝ} (inhabited : S.Nonempty) (bounded : BddAbove S) :
    IsLUB S (sSup S) := isLUB_csSup inhabited bounded
abbrev RealSupremum := @p013_l02

theorem p013_l04 {S : Set ℝ} (inhabited : S.Nonempty) (bounded : BddBelow S) :
    IsGLB S (sInf S) ∧ sInf S = -sSup (Neg.neg '' S) := by
  refine ⟨isGLB_csInf inhabited bounded, ?_⟩
  have upper : IsLUB (Neg.neg '' S) (-sInf S) := by
    constructor
    · rintro _ ⟨x, member, rfl⟩
      exact neg_le_neg (csInf_le bounded member)
    · intro bound above
      apply neg_le.mpr
      apply le_csInf inhabited
      intro x member
      exact neg_le.mp (above (mem_image_of_mem _ member))
  have equality := upper.unique (isLUB_csSup (inhabited.image _) ⟨_, upper.1⟩)
  rw [← equality, neg_neg]
abbrev InfimumByReflection := @p013_l04

theorem proposition_0_3_1 {S : Set ℝ} (inhabited : S.Nonempty) (bounded : BddAbove S)
    (M : ℝ) : M = sSup S ↔ M ∈ upperBounds S ∧ ∀ ε > 0, ∃ x ∈ S, M - ε < x := by
  constructor
  · rintro rfl
    exact ⟨(isLUB_csSup inhabited bounded).1,
      fun _ positive => exists_lt_of_lt_csSup inhabited (sub_lt_self _ positive)⟩
  · rintro ⟨above, approach⟩
    refine le_antisymm ?_ (csSup_le inhabited (fun _ member => above member))
    by_contra! gap
    obtain ⟨x, member, close⟩ := approach (M - sSup S) (sub_pos.mpr gap)
    linarith [le_csSup bounded member]
abbrev SupremumApproximation := @proposition_0_3_1

theorem p013_l13 {S : Set ℝ} (inhabited : S.Nonempty) (bounded : BddBelow S)
    (m : ℝ) : m = sInf S ↔ m ∈ lowerBounds S ∧ ∀ ε > 0, ∃ x ∈ S, x < m + ε := by
  constructor
  · rintro rfl
    exact ⟨(isGLB_csInf inhabited bounded).1,
      fun _ positive => exists_lt_of_csInf_lt inhabited (lt_add_of_pos_right _ positive)⟩
  · rintro ⟨below, approach⟩
    refine le_antisymm (le_csInf inhabited (fun _ member => below member)) ?_
    by_contra! gap
    obtain ⟨x, member, close⟩ := approach (sInf S - m) (sub_pos.mpr gap)
    linarith [csInf_le bounded member]
abbrev InfimumApproximation := @p013_l13

def p013_l15 : ℝ × ℝ ≃ ℂ where
  toFun pair := ⟨pair.1, pair.2⟩
  invFun z := (z.re, z.im)
  left_inv _ := rfl
  right_inv _ := rfl
abbrev ComplexCoordinates := p013_l15

theorem p013_l16 (x y u v : ℝ) :
    p013_l15 (x, y) + p013_l15 (u, v) = p013_l15 (x + u, y + v) ∧
    p013_l15 (x, y) * p013_l15 (u, v) = p013_l15 (x * u - y * v, x * v + y * u) :=
  ⟨rfl, rfl⟩
abbrev ComplexPairOperations := p013_l16

theorem p013_l19 : p013_l15 (0, 1) * p013_l15 (0, 1) = p013_l15 (-1, 0) := by
  rw [(p013_l16 0 1 0 1).2]
  norm_num
abbrev ImaginaryUnitSquare := p013_l19

theorem p013_l21 (x y : ℝ) : p013_l15 (x, y) = (x : ℂ) + Complex.I * y := by
  rw [mul_comm Complex.I]
  exact Complex.mk_eq_add_mul_I x y
abbrev ComplexDecomposition := p013_l21

theorem p013_l23 (x y : ℝ) : ‖p013_l15 (x, y)‖ = Real.sqrt (x ^ 2 + y ^ 2) :=
  Complex.norm_eq_sqrt_sq_add_sq _
abbrev ComplexModulus := p013_l23

theorem p013_l27 (x y z : ℂ) : ‖x + y‖ ≤ ‖x‖ + ‖y‖ ∧ ‖x - y‖ ≤ ‖x - z‖ + ‖z - y‖ :=
  ⟨norm_add_le _ _, by simpa only [sub_add_sub_cancel] using norm_add_le (x - z) (z - y)⟩
abbrev ComplexTriangle := p013_l27

end Vasudeva.MetricSpaces.Chapter00
